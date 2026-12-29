#!/usr/bin/env python3
"""Sample resident memory of one local verification job and its descendants."""
import collections
from pathlib import Path
import resource
import subprocess
import sys
import time


def sample(root):
    stack, seen = [root], set()
    total = 0
    names = set()
    inaccessible = 0
    while stack:
        pid = stack.pop()
        if pid in seen:
            continue
        seen.add(pid)
        base = Path("/proc")/str(pid)
        try:
            for task in (base/"task").iterdir():
                try:
                    stack.extend(map(int, (task/"children").read_text().split()))
                except (FileNotFoundError, ProcessLookupError):
                    continue
            names.add((base/"comm").read_text().strip())
            for line in (base/"smaps_rollup").read_text().splitlines():
                if line.startswith("Pss:"):
                    total += int(line.split()[1])
        except (FileNotFoundError, ProcessLookupError):
            pass
        except PermissionError:
            inaccessible += 1
    return total, names, inaccessible


def main():
    if sys.argv[1:] not in (["scripts/verify.sh"], ["scripts/compare.sh"]):
        raise SystemExit("Pass scripts/verify.sh or scripts/compare.sh")
    start = time.monotonic()
    job = subprocess.Popen(sys.argv[1:])
    highest = missing = 0
    visits = collections.defaultdict(list)
    while job.poll() is None:
        point = time.monotonic()-start
        resident, names, errors = sample(job.pid)
        missing = max(missing, errors)
        highest = max(highest, resident)
        for name in sorted(names):
            visits[name].append(point)
        try:
            job.wait(timeout=5)
        except subprocess.TimeoutExpired:
            continue
    used = resource.getrusage(resource.RUSAGE_CHILDREN)
    elapsed = time.monotonic()-start
    print("Elapsed %.2f s, user %.2f s, system %.2f s" %
          (elapsed, used.ru_utime, used.ru_stime))
    print("Linux maximum RSS per process", used.ru_maxrss, "KiB")
    print("Peak sampled tree PSS (5 s intervals)", highest, "KiB",
          "maximum inaccessible processes", missing)
    for name, points in sorted(visits.items()):
        if name in {"con-ron", "leanchecker", "lean4export", "lean", "lake"}:
            print("%s sampled from %.1f s to %.1f s" % (name, min(points), max(points)))
    raise SystemExit(job.returncode)


if __name__ == "__main__":
    main()

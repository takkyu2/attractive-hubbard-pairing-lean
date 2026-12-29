#!/usr/bin/env python3
"""One build of the complete project plus independent checks on a Linux host."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
THEOREMS = ["AH.fermions", "AH.peierls_response", "AH.paired_phases"]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
IMPORT = re.compile(r"^(?:public )?import (\w+(?:\.\w+)+)$", re.M)
BAD = re.compile(r"\b(?:sorry|sorryAx|native_decide|unsafe|run_tac|run_cmd|macro_rules|elab)\b")
LICENSE = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
REVISION = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"


def require(cond, what):
    if not cond:
        raise ValueError(what)


def inventory():
    inputs, graph = [], {}
    total = longest = count = public_bytes = 0
    for directory, folders, files in os.walk(ROOT):
        folders[:] = sorted(folder for folder in folders
                            if folder not in (".git", ".lake", ".scratch", "__pycache__"))
        for name in sorted(files):
            p = Path(directory)/name
            if re.search(r"\.~\d+~$", name):
                continue  # VM source version backups are outside the public checkout.
            path = p.relative_to(ROOT)
            require(p.is_file() and not p.is_symlink(), path)
            public_bytes += p.stat().st_size
            if path.suffix != ".lean":
                if path.suffix in (".py", ".sh", ".toml", ".json", ".yaml") or name in (
                        "lean-toolchain", "LICENSE"):
                    inputs.append(path)
                continue
            inputs.append(path)
            raw = p.read_bytes()
            s = raw.decode("utf-8")
            lines = s.count("\n")+int(not s.endswith("\n"))
            require(s.startswith("module\n") and lines <= 10000 and not BAD.search(s), path)
            module = ".".join(path.with_suffix("").parts)
            imports = IMPORT.findall(s)
            require(len(imports) == len(re.findall(r"^(?:public )?import\b", s, re.M)), path)
            deps = {imp for imp in imports if not imp.startswith("Mathlib.")}
            graph[module] = deps
            if module == "Challenge":
                require(lines <= 1000 and len(raw) <= 100*1024 and not deps, path)
                require(re.findall(r"^private axiom (.*)$", s, re.M) ==
                        ["problem₁ : CAR", "problem₂ : TwistLaw", "problem₃ : LowTemperature"],
                        "Unexpected problem declarations")
                print("Challenge", lines, "lines", len(raw), "bytes, independent Mathlib imports")
            else:
                require("Challenge" not in deps and not re.search(r"\baxiom\b", s), path)
            if module in ("Solution", "Challenge"):
                names = ["AH."+n for n in re.findall(r"^theorem (\w+)", s, re.M)]
                require(names == THEOREMS, path)
            count += 1
            total += lines
            longest = max(longest, lines)
    used = set().union(*graph.values())
    require(used <= graph.keys(), sorted(used - graph.keys()))
    targets = sorted(graph.keys()-used)
    require({"Challenge", "Solution"} <= set(targets), targets)
    seen, stack = set(), ["Solution"]
    while stack:
        name = stack.pop()
        if name not in seen:
            seen.add(name)
            stack.extend(graph[name])
    require("Challenge" not in seen, "Solution imports the question sheet")
    require(public_bytes <= 524288000, "Checkout too large")
    print("Lean files", count, "lines", total, "longest file", longest,
          "Solution closure", len(seen), "local modules")
    print("Inspected checkout bytes", public_bytes, "Lake roots", len(targets))
    def read(name):
        return json.loads((ROOT/name).read_text())
    require((ROOT/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0", "Lean pin")
    require(hashlib.sha256((ROOT/"LICENSE").read_bytes()).hexdigest() == LICENSE, "License")
    packages = read("lake-manifest.json")["packages"]
    require([p["rev"] for p in packages if p["name"] == "mathlib"] == [REVISION], "Mathlib pin")
    require(read("comparator.json") == dict(challenge_module="Challenge", solution_module="Solution",
            theorem_names=THEOREMS, permitted_axioms=AXIOMS), "Comparator")
    meta = read("formalization.yaml")
    require(meta["version"] == "v0.4" and meta["alignment"]["targets"] == THEOREMS and
            meta["status"]["axioms"] == AXIOMS and meta["project"]["license"] == "Apache-2.0",
            "Metadata")
    digest = hashlib.sha256()
    for p in sorted(inputs):
        digest.update((hashlib.sha256((ROOT/p).read_bytes()).hexdigest()+"  "+str(p)+"\n").encode())
    print("Input digest", digest.hexdigest(), "files", len(inputs))
    return targets


def run(cmd, live=False):
    result = subprocess.run(cmd, cwd=ROOT, stdout=None if live else subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise RuntimeError((cmd[:4], result.returncode, result.stdout))
    return result.stdout or ""


def build(targets):
    run(["lake", "build", *targets], live=True)
    return run([sys.executable, "-B", "scripts/axioms.py"])


def main(jobs):
    require(1 <= jobs <= 4, "Parallelism")
    require(all(os.environ[t] == "1" for t in ("LEAN_NUM_THREADS", "OMP_NUM_THREADS",
            "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS")) and os.environ["PYTHONHASHSEED"] == "0",
            "Use scripts/verify.sh")
    t0 = time.monotonic()
    targets = inventory()
    print("Single pass, up to", jobs, "jobs, one thread per process")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = [("Lean and axiom audit", pool.submit(build, targets))]
        for f in ("electron", "records", "exact"):
            results.append((f, pool.submit(run, [sys.executable, "-B", f"scripts/{f}.py"])))
        for label, result in results:
            print(label)
            print(result.result(), end="")
    print("All checks passed. Elapsed %.2f s" % (time.monotonic()-t0))


if __name__ == "__main__":
    main(int(sys.argv[1]))

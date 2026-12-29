#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -s) == Linux ]] || { echo 'Use the Linux verification host.' >&2; exit 2; }
[[ $# == 0 ]] || { echo "Usage: $0" >&2; exit 2; }
export PATH="$HOME/.elan/bin:/opt/palomar/bin:/usr/local/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C.UTF-8
unset LEAN_PATH LEAN_SRC_PATH

# The public config stays portable. Pin the verified checker for this toolchain.
checker=$(command -v con-ron)
export COMPARATOR_BWRAP="$(command -v bwrap)"
test -x "$COMPARATOR_BWRAP"
mkdir -p .lake/audit
run=$(mktemp -d "$(pwd -P)/.lake/audit/comparison.XXXXXXXX")
config="$run/config.json"
trap 'rm -f -- "$config"; rmdir -- "$run" 2>/dev/null || true' EXIT
python3 -B - "$config" "$checker" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

config, checker = map(Path, sys.argv[1:])
expected = {
    "challenge_module": "Challenge",
    "solution_module": "Solution",
    "theorem_names": ["AH.fermions", "AH.peierls_response", "AH.paired_phases"],
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
}
cfg = json.loads(Path("comparator.json").read_text())
if cfg != expected:
    raise SystemExit("Unexpected public comparator configuration")
digest = hashlib.sha256(checker.read_bytes()).hexdigest()
if digest != "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de":
    raise SystemExit("Expected the Palomar con-ron binary pinned for v4.36.0")
print("con-ron SHA256", digest, "--jobs=2 --verified")
cfg["external_kernels"] = {"con-ron": [str(checker), "--jobs=2", "--verified"]}
with config.open("x") as out:
    json.dump(cfg, out, indent=2)
PY
lean --version
"$COMPARATOR_BWRAP" --version
nice -n 10 lake comparator --config "$config"

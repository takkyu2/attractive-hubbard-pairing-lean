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

JOBS=${VERIFY_JOBS:-4}
[[ "$JOBS" =~ ^[1-4]$ ]] || { echo 'Set VERIFY_JOBS between 1 and 4' >&2; exit 2; }
lean --version
nice -n 10 python3 -B -u scripts/verify.py "$JOBS"

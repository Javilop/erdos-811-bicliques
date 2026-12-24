#!/usr/bin/env bash
# Run in the directory containing Bicliques.lean after lake build.
set -euo pipefail
export LEAN_NUM_THREADS=1
LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -n "$LEAN_PATH"
export LEAN_PATH
mkdir -p logs
python3 -B -u verify.py 2>&1 | tee logs/latin-controls.txt
leanchecker -v --fresh Bicliques 2>&1 | tee logs/kernel-Bicliques.txt
grep -Fxq 'replaying Bicliques with --fresh' logs/kernel-Bicliques.txt
echo 'Fresh replay of Bicliques including imports passed.'

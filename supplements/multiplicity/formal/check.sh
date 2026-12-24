#!/usr/bin/env bash
# Run in the directory containing Multiplicity.lean after lake build.
set -euo pipefail
export LEAN_NUM_THREADS=1
LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -n "$LEAN_PATH"
export LEAN_PATH
mkdir -p logs
python3 -B -u verify.py 2>&1 | tee logs/multiplicity-controls.txt
leanchecker -v --fresh Multiplicity 2>&1 | tee logs/kernel-Multiplicity.txt
grep -Fxq 'replaying Multiplicity with --fresh' logs/kernel-Multiplicity.txt
echo 'Fresh replay of Multiplicity including imports passed.'

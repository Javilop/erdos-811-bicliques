#!/usr/bin/env bash
# Run in the directory containing Twos.lean after lake build.
set -euo pipefail
export LEAN_NUM_THREADS=1
LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -n "$LEAN_PATH"
export LEAN_PATH
mkdir -p logs
python3 -B -u verify_twos.py 2>&1 | tee logs/twos-controls.txt
leanchecker -v --fresh Twos 2>&1 | tee logs/kernel-Twos.txt
grep -Fxq 'replaying Twos with --fresh' logs/kernel-Twos.txt
echo 'Fresh replay of Twos including imports passed.'

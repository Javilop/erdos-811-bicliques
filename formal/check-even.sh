#!/usr/bin/env bash
# Run in the directory containing Twos.lean and TwosEven.lean after lake build.
set -euo pipefail
export LEAN_NUM_THREADS=1
LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -n "$LEAN_PATH"
export LEAN_PATH
mkdir -p logs
python3 -B -u verify_twos.py 2>&1 | tee logs/twos-controls.txt
python3 -B -u verify_even.py 2>&1 | tee logs/even-controls.txt
leanchecker -v --fresh TwosEven 2>&1 | tee logs/kernel-TwosEven.txt
grep -Fxq 'replaying TwosEven with --fresh' logs/kernel-TwosEven.txt
echo 'Fresh replay of TwosEven including Twos and all imports passed.'

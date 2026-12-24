#!/usr/bin/env bash
# Use WIDE_JOBS to set the number of disjoint slices of each enumeration.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
pids=()
cleanup() {
  if [[ ${#pids[@]} -gt 0 ]]; then
    for pid in "${pids[@]}"; do kill "$pid" 2>/dev/null || true; done
  fi
  rm -rf "$tmp"
}
trap cleanup EXIT
jobs=${WIDE_JOBS:-1}
[[ "$jobs" =~ ^[1-9][0-9]?$ && "$jobs" -le 32 ]]
"${CXX:-c++}" -std=c++20 -O3 -march=native -Wall -Wextra wide_check.cpp -o "$tmp/wide"
"$tmp/wide" --quick < wide_starters.txt
python3 -IB wide_light.py
for ((i=0;i<jobs;i++)); do
  "$tmp/wide" "$i" "$jobs" < wide_starters.txt > "$tmp/$i.log" &
  pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do
  wait "$pid" || failed=1
done
pids=()
cat "$tmp"/*.log
test "$failed" -eq 0
python3 -IB wide_totals.py "$tmp"/*.log

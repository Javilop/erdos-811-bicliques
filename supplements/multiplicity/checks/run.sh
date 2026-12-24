#!/usr/bin/env bash
# Run in a temporary build directory and do not overwrite the supplied files.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for f in four_five repairs double controls45 rectangles symmetry exact controls; do
  python3 -B "$f.py"
done
for f in verify count; do
  c++ -std=c++20 -Wall -Wextra -pedantic -O3 "$f.cpp" -o "$tmp/$f"
  "$tmp/$f" < square.txt
done

c++ -std=c++20 -Wall -Wextra -pedantic -O3 four_five_alt.cpp -o "$tmp/twenty"
"$tmp/twenty" > "$tmp/report"
head -n 20 "$tmp/report" | cmp - twenty.txt
tail -n +21 "$tmp/report"

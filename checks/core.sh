#!/bin/bash
# Called from the project root. C++20 with 128-bit integer support.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
CC=${CC:-cc}
CXX=${CXX:-c++}
compilecpp() {
  "$CXX" -std=c++20 -O3 -Wall -Wextra -Wpedantic "$1.cpp" -o "$tmp/$1"
}
for code in twos_check odd5_check planes_check halves_bounds small_groups twoside_alt three_six; do
  python3 -B "$code.py"
done
for code in sixes sevens;do
  "$CC" -std=c11 -O3 -Wall -Wextra -Wpedantic "$code"_check.c -o "$tmp/$code"
  "$tmp/$code"
done
for code in odd5_alt sixes_alt sevens_alt planes_alt layers_check layers_alt;do
  compilecpp "$code"
  "$tmp/$code"
done
compilecpp rectangles_degrees
"$tmp/rectangles_degrees" > "$tmp/degrees"
cmp "$tmp/degrees" rectangles_degrees.txt
compilecpp rectangles_degrees_alt
"$tmp/rectangles_degrees_alt" < rectangles_degrees.txt
python3 -B rectangles_bounds.py
for family in twoside tripleside halves rectangles;do
  for method in check alt;do
    if [[ "$family" = twoside && "$method" = alt ]];then continue;fi
    code="$family"_"$method"
    compilecpp "$code"
    "$tmp/$code" < "$family"_starters.txt
  done
done
echo 'The small sides, the octahedron and the six square cases passed.'

"""Check the slice coverage and compare with the unsliced totals."""
import re
import sys
from pathlib import Path

expected = {(7,15): 1059588, (7,17): 22561158, (9,11): 186282046}
by_case = {k:{} for k in expected}
width = len(sys.argv)-1
assert __debug__ and 1 <= width <= 64
for file in sys.argv[1:]:
    rows = Path(file).read_text().splitlines()
    found = set()
    for row in rows:
        hit = re.fullmatch(r"a=(\d+) b=(\d+) slice=(\d+)/(\d+) lists=(\d+) forced=(\d+) large=(\d+) maxdim=(\d+)", row)
        if hit:
            a,b,i,w,n,f,l,d = map(int,hit.groups())
            assert (a,b) in by_case and (a,b) not in found
            assert i not in by_case[a,b] and w == width and i < w and f <= n and l <= n
            by_case[a,b][i] = n
            found.add((a,b))
    assert found == set(expected)
    assert rows[-1] == f"All three odd bases passed for slice {i} of {width} (zero-based)"
for key, value in by_case.items():
    assert set(value)==set(range(width)) and sum(value.values()) == expected[key]
    print(key,"passed",expected[key],"row lists")

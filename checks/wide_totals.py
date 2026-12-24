"""Check slice coverage against the number of affine orbits of row sets."""
from pathlib import Path
import re
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from wide_light import orbit

def main(files):
    assert __debug__ and files
    sizes = {tuple(map(int, r.split()[:2])): int(r.split()[2])
             for r in Path(__file__).with_name("wide_starters.txt").read_text().splitlines()}
    assert len(sizes) == 26
    data = {}
    width = len(files)
    for file in files:
        lines = Path(file).read_text().splitlines()
        assert len(lines) == 27
        for line in lines[:-1]:
            match = re.fullmatch(r"a=(\d+) b=(\d+) slice=(\d+)/(\d+) finite=(\d+) infinity=(\d+) screened=(\d+) exact=(\d+)", line)
            assert match is not None, line
            a,b,i,w,x,y,s,e = map(int, match.groups())
            assert (a,b) in sizes and (a,b,i) not in data and w == width and 0 <= i < w
            assert s+e <= x+y
            data[a,b,i] = x,y
        assert lines[-1] == f"Passed all 26 exclusions for slice {i} of {width} (zero-based)"
    combined = distinct = 0
    for (a,b), u in sorted(sizes.items()):
        q = a*b-1+a*b%2
        expected = orbit(q,u,a)
        observed = [sum(data[a,b,i][j] for i in range(width)) for j in range(2)]
        assert all(m <= n for m,n in zip(expected,observed)), (a,b,expected,observed)
        print((a,b), "orbits", expected, "lists including ties", observed)
        combined += sum(observed)
        distinct += sum(expected)
    assert distinct == 870080926
    print(f"All 26 cases passed, {distinct} affine orbits and {combined} normalized lists.")

if __name__ == "__main__":
    main(sys.argv[1:])

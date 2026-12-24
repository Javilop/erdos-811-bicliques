"""Check the article data and reject altered tables, pairings and counts."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from rectangles import PAIRS, PATH, require


def paper():
    s = PATH.parents[1].joinpath("paper.tex").read_text()
    table = re.findall(r"\\mathtt\{([0-9ab]{12})\}", s)[:12]
    require(table[::2] + table[1::2] == PATH.read_text().splitlines())
    pairs = re.search(r"\n ij&(.*?)\n", s)[1].replace(r"\mathtt ", "").rstrip("\\")
    require(pairs.split("&") == PAIRS)
    require(r"\frac{545}{4}d^6-\frac{415}{8}d^5+\frac{15}{4}d^4" in s)
    require(r"(110-o(1))d^6" in s and r"19n^6" in s)
    print("Article rows, pairs and bounds matched.")


def changes():
    for k in (0,1,6,11):
        old = PATH.read_text().splitlines()[k]
        yield "square.txt", old, old[:k]+str(k%3)+old[k+1:], "symmetry.py"
    for pair in PAIRS[:4]:
        yield "rectangles.py", '"'+pair+'"', '"00"', "rectangles.py"
    for old, new in [("220,200,30","220,200,31"),("130,110,110","130,109,110"),
                     ("160,120,90","160,120,91")]:
        yield "exact.py", old, new, "exact.py"
    yield "symmetry.py", "0,9,6,3", "0,8,6,3", "symmetry.py"
    yield "rectangles.py", "20:792", "20:791", "rectangles.py"
    yield "rectangles.py", "== 420", "== 421", "rectangles.py"
    yield "rectangles.py", "11*d", "12*d", "rectangles.py"


def run():
    paper()
    names = ["square.txt", "rectangles.py", "symmetry.py", "exact.py"]
    texts = {f: PATH.with_name(f).read_text() for f in names}
    with tempfile.TemporaryDirectory() as temp:
        for i, (name, old, new, script) in enumerate(changes(), 1):
            require(old in texts[name] and old != new)
            for f in names:
                src = texts[f]
                if f == name:
                    src = src.replace(old, new, 1)
                Path(temp, f).write_text(src)
            res = subprocess.run([sys.executable, "-B", script], cwd=temp, text=True,
                                 capture_output=True, timeout=60)
            if res.returncode != 1 or "ArithmeticError: Finite check failed" not in res.stderr:
                raise RuntimeError(f"Unexpected control outcome in {name}, {old}: {res.stderr}")
    print(f"Rejected {i} alterations.")


if __name__ == "__main__":
    run()

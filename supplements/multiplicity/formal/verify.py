#!/usr/bin/env python3
"""Check the Lean theorem inventory, displayed rows and altered signatures."""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import tempfile

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MODULES = ["Square","Obstruction","Halves","Balance","Events","Projection","Multiplicity"]
CHANGES = [
    ["diagonalEntry","= 3","= 2"],
    ["symmetryLaw","= L j i","≠ L j i"],
    ["latinLaw","k = j","k ≠ j"],
    ["rawMask","4095","4094"],
    ["rawMask","cover a b c d","cover a b c a"],
    ["noCover","Y j","Y (j-j)"],
    ["noCover","X i","X (i-i)"],
    ["mateSwap","partner (partner i)","partner i"],
    ["shiftVertex","hue i","hue 0"],
    ["shiftVertex","hit c 3","hit c 4"],
    ["shiftVertex","2 +","1 +"],
    ["uniform","y ≠ x","y = x"],
    ["uniform","2*t","2*t+1"],
    ["uniform","colour x y","colour x x"],
    ["outsideCount","k ≠ i","k = i"],
    ["outsideCount","= 6","= 5"],
    ["projection","x ≠ none","x = none"],
    ["projection","y ≠ none","y = none"],
    ["projection","y ≠ mate x","y = mate x"],
    ["projection","root y","root x"],
    ["upper","Even d","Even (d+1)"],
    ["upper","f x y = f y x","f x y = f y y"],
    ["upper","f x y = f y x","f x y ≠ f y x"],
    ["upper","y ≠ x","y = x"],
    ["upper","c) = d","c) = d+1"],
    ["upper","(maps f) ≤ 19","(maps f) ≤ 18"],
    ["upper","(copies f) ≤ 19","(copies f) ≤ 18"],
    ["upper","1)^6 ∧","1)^5 ∧"],
    ["upper","copies f) ≤ 19*(12*d+1)^6","copies f) ≤ 19*(12*d+1)^5"]
]


def theorem_names(source):

    namespaces, names = [], []
    for line in source.splitlines():
        if line.startswith("namespace "):
            namespaces.append(line.split()[1])
        elif line.startswith("end "):
            if namespaces.pop() != line.split()[1]:
                raise SystemExit("unmatched namespace")
        elif m := re.match(r"^(?:@\[simp\] )?theorem ([\w.]+)", line):
            names.append(".".join(namespaces+[m.group(1)]))
    if namespaces:
        raise SystemExit("unclosed namespace")
    return names


def run(path, machine=False):
    cmd = ["lean", "-j1", "-s65536", "-DwarningAsError=true"]
    if machine:
        cmd.append("--json")
    return subprocess.run(cmd + [str(path)], text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=360)


def main():
    proof = "\n".join(Path(x+".lean").read_text(encoding="utf-8") for x in MODULES)
    audit = Path("Review.lean").read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", proof + audit):
        raise SystemExit("inspect proof source before continuing")
    names = theorem_names(proof)
    if len(names) != 34 or len(set(names)) != len(names):
        raise SystemExit("public theorem inventory changed")
    table = Path("../checks/square.txt").read_text().splitlines()
    grid = Path("Square.lean").read_text().split("def digit")[0]
    raw = re.findall(r"^  \| (\d+) => (0x[0-9a-f]+)$", grid, flags=re.M)
    codes = [(str(i), "0x"+s[::-1]) for i,s in enumerate(table)]
    if raw != codes or len(codes) != 12:
        raise SystemExit("packed rows differ from the displayed square")
    pairs = ["01","12","47","5b","56","0b","29","78","68","49","3a"]
    halves = Path("Halves.lean").read_text()
    h,m = [int(x,16) for x in re.findall("0x[0-9a-f]+", halves)]
    actual = []
    for i in range(24):
        j = (m >> (5*i)) & 31
        if not 0 <= j < 24 or ((h >> (4*i)) & 15) != int(table[i//2][j//2],16):
            raise SystemExit("invalid half labels")
        if i < j:
            actual.append((int(table[i//2][j//2],16),f"{i//2:x}{j//2:x}"))
    if [p for _,p in sorted(actual)] != pairs:
        raise SystemExit("the matching differs from the proof")
    good = run("Review.lean")
    rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                      good.stdout)
    if (good.returncode or [k for k, _ in rows] != names
            or any(s and not set(s.split(", ")) <= STANDARD for _, s in rows)):
        print(good.stdout)
        raise SystemExit("axiom reports or signature checks failed")
    print(good.stdout, end="")
    count = len(re.findall(r"^theorem ", audit, re.M))
    if count != 11:
        raise SystemExit("signature inventory changed")
    print(f"Checked {len(rows)} axiom reports and {count} positive signatures")
    body = audit[:audit.index("theorem diagonalEntry ")]
    lines = {}
    for idx, (name, old, new) in enumerate(CHANGES):
        lo = audit.index(f"theorem {name} ")
        hi = audit.index("\n\n", lo)
        stmt, sep, term = audit[lo:hi].partition(" :=\n")
        if not sep or stmt.count(old) != 1 or old == new or "\n" in term:
            raise SystemExit(f"ambiguous change in {name}: {old}")
        stmt = stmt.replace(f"theorem {name} ", f"theorem bad{idx} ").replace(old, new)
        body += stmt + sep
        lines[body.count("\n")+1] = (name, old, new)
        body += term + "\n\n"
    body += "end Check34\n"
    with tempfile.TemporaryDirectory(dir=".") as scratch:
        path = Path(scratch, "Control.lean")
        path.write_text(body, encoding="utf-8")
        bad = run(path, True)
    errors = [json.loads(s) for s in bad.stdout.splitlines() if s.strip()]
    if (bad.returncode != 1 or len(errors) != len(CHANGES)
            or Counter(m["pos"]["line"] for m in errors) != Counter(lines.keys())
            or any(m["severity"] != "error" or "type mismatch" not in m["data"].lower()
                   for m in errors)):
        for m in errors:
            print(m['pos']['line'], lines.get(m['pos']['line']), m["data"][:90])
        raise SystemExit("unexpected negative control result")
    for item in lines.values():
        print(f"Rejected {item[0]} with {item[1]!r} changed to {item[2]!r}")
    print(f"All {len(CHANGES)} altered signatures rejected on the proof lines")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Check the Lean theorem inventory, displayed rows and altered signatures."""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import tempfile

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MODULES = ["Grid","Parts","Count","Lift","Projection","TwoNine","Latin","TwoFive","ThreeThree","FourFour","Bicliques"]
CHANGES = [
    ("diagonalEntry", "= 17", "= 16"),
    ("rowLaw", "k = j", "k ≠ j"),
    ("classSize", "x ≠ y", "x = y"),
    ("classSize", "% 2 = 1", "% 2 = 0"),
    ("classLaw", "(K29.Q y z)", "(K29.Q y x)"),
    ("noCover", "X 0 ≠ X 1", "X 0 = X 1"),
    ("noCover", "Z e.2", "Z 0"),
    ("room", "322 ≤ d", "320 ≤ d"),
    ("room", "Even d", "Even (d+1)"),
    ("room", "(d+1)/17", "(d+1)/16"),
    ("sumRule", "+K29.hit", "-K29.hit"),
    ("projected", "K29.project ∘ z", "fun _ : Fin 9 => K29.project (z 0)"),
    ("restored", "z e.2", "z 0"),
    ("cyclicSymmetry", " x y =", " x y ≠"),
    ("cyclicBalance", "q ≠ p", "q = p"),
    ("cyclicBalance", "c) = d", "c) = d+1"),
    ("latinProjection", "r + 1", "r + 2"),
    ("latinProjection", "g (b e)", "g (a e)"),
    ("ternary", "z p.2", "z 0"),
    ("binary", "x p.1", "x 0"),
    ("two_nine", "5797 ≤ n", "5796 ≤ n"),
    ("two_nine", "n % 36 = 1", "n % 18 = 1"),
    ("three_three", "d % 16 = 7", "d % 16 = 8"),
    ("two_five", "d % 18 = 8", "d % 18 = 7"),
    ("two_nine", "f x y = f y x", "f x y ≠ f y x"),
    ("two_nine", "y ≠ x", "y = x"),
    ("two_nine", "c) = d", "c) = d+1"),
    ("two_nine", "i ≠ k ∨ j ≠ l", "i ≠ k ∧ j ≠ l"),
    ("two_nine", "f (x i) (z j) = f", "f (x i) (z j) ≠ f"),
    ("two_nine", "→ Fin 18),", "→ Fin 19),"),
    ("three_three", "f x y = f y x", "f x y ≠ f y x"),
    ("three_three", "y ≠ x", "y = x"),
    ("three_three", "c) = d", "c) = d+1"),
    ("three_three", "i ≠ k ∨ j ≠ l", "i ≠ k ∧ j ≠ l"),
    ("three_three", "f (x i) (z j) = f", "f (x i) (z j) ≠ f"),
    ("three_three", "→ Fin 9,", "→ Fin 10,"),
    ("two_five", "f x y = f y x", "f x y ≠ f y x"),
    ("two_five", "y ≠ x", "y = x"),
    ("two_five", "c) = d", "c) = d+1"),
    ("two_five", "i ≠ k ∨ j ≠ l", "i ≠ k ∧ j ≠ l"),
    ("two_five", "f (x i) (z j) = f", "f (x i) (z j) ≠ f"),
    ("two_five", "→ Fin 10,", "→ Fin 11,"),
    ("orderFifteen", "x p.1", "x 0"),
    ("finiteCheck", "< 32767", "< 32766"),
    ("four_four", "30 = 14", "30 = 15"),
    ("four_four", "→ Fin 16,", "→ Fin 17,"),
    ("four_four", "f x y = f y x", "f x y ≠ f y x"),
    ("four_four", "y ≠ x", "y = x"),
    ("four_four", "c) = d", "c) = d+1"),
    ("four_four", "i ≠ k ∨ j ≠ l", "i ≠ k ∧ j ≠ l"),
    ("four_four", "f (x i) (z j) = f", "f (x i) (z j) ≠ f"),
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
    audit = Path("LatinAudit.lean").read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", proof + audit):
        raise SystemExit("inspect proof source before continuing")
    names = theorem_names(proof)
    if len(names) != 105 or len(set(names)) != len(names):
        raise SystemExit("public theorem inventory changed")
    table = Path("../checks/two-nine.txt").read_text().splitlines()
    grid = Path("Grid.lean").read_text()
    raw = re.findall(r"^  \| (\d+) => (0x[0-9a-f]+)$", grid, flags=re.M)
    codes = [(str(i), hex(sum(int(x) << (5*j) for j,x in enumerate(row.split()))))
             for i,row in enumerate(table)]
    if raw != codes or len(codes) != 18:
        raise SystemExit("packed rows differ from the displayed square")
    good = run("LatinAudit.lean")
    rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                      good.stdout)
    if (good.returncode or [k for k, _ in rows] != names
            or any(s and not set(s.split(", ")) <= STANDARD for _, s in rows)):
        print(good.stdout)
        raise SystemExit("axiom reports or signature checks failed")
    print(good.stdout, end="")
    count = len(re.findall(r"^theorem ", audit, re.M))
    if count != 20:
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
    body += "end LatinCheck\n"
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

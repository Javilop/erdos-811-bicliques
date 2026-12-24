#!/usr/bin/env python3
"""Check all public theorems, the article matrix and altered signatures."""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import tempfile

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
CHANGES = [
    ("diagonalEntry", "= star", "= 0"),
    ("row", "k = j", "k ≠ j"),
    ("quotient", "Avoid y z c", "Avoid x x c"),
    ("degrees", "12 ≤ s", "11 ≤ s"),
    ("degrees", "y ≠ x", "y = x"),
    ("degrees", "= s*(s-1)", "= s*s"),
    ("gateChange", "+ hit c star", "- hit c star"),
    ("cliqueChange", "((s-1:ℕ):ℤ)", "(s:ℤ)"),
    ("narrowRule", "colour x y ≠ star", "colour x y = star"),
    ("quotientRule", "project x ≠ project y", "project x = project y"),
    ("quotientRule", "colour x y ≠ star", "colour x y = star"),
    ("projection", "fun i => project (v i)", "fun i : Node => project (v (0,i.2))"),
    ("eliminated", "¬ Rainbow", "Rainbow"),
    ("vertices", "+1", "+2"),
    ("repeated", "¬ (i = k ∧ j = l)", "i = k ∧ j = l"),
    ("repeated", "¬ (i = l ∧ j = k)", "i = l ∧ j = k"),
    ("full", "12 ≤ s", "11 ≤ s"),
    ("full", "→ Fin 12,", "→ Fin 13,"),
    ("full", "f x y = f y x", "f x y ≠ f y x"),
    ("full", "y ≠ x", "y = x"),
    ("full", " = s*(s-1))", " = s*s)"),
    ("full", "i.1 ≠ j.1", "i.1 = j.1"),
    ("full", "k.1 ≠ l.1", "k.1 = l.1"),
    ("full", "¬ (i = l ∧ j = k)", "¬ (i = l ∧ j ≠ k)"),
    ("full", "f (v i) (v j) = f", "f (v i) (v j) ≠ f"),
    ("unbounded", "N < n", "N = n"),
    ("unbounded", "12*d+1", "12*d"),
    ("unbounded", "0 < d", "0 = d"),
    ("unbounded", " = d)", " = d+1)"),
    ("unbounded", "Function.Injective v", "Function.Surjective v"),
]


def theorem_names(source):

    namespaces, names = [], []
    for line in source.splitlines():
        if line.startswith("namespace "):
            namespaces.append(line.split()[1])
        elif line.startswith("end "):
            assert namespaces.pop() == line.split()[1]
        elif m := re.match(r"^(?:@\[simp\] )?theorem ([\w.]+)", line):
            names.append(".".join(namespaces+[m.group(1)]))
    assert not namespaces
    return names


def run(path, machine=False):
    cmd = ["lean", "-j1", "-s65536", "-DwarningAsError=true"]
    if machine:
        cmd.append("--json")
    return subprocess.run(cmd + [str(path)], text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=360)


def main():
    proof = Path("Twos.lean").read_text(encoding="utf-8")
    audit = Path("TwosAudit.lean").read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", proof + audit):
        raise SystemExit("inspect proof source before continuing")
    names = theorem_names(proof)
    if len(names) != 51 or len(set(names)) != len(names):
        raise SystemExit("public theorem inventory changed")
    names.append("TwosCheck.display_matches")
    good = run("TwosAudit.lean")
    rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                      good.stdout)
    if (good.returncode or [k for k, _ in rows] != names
            or any(s and not set(s.split(", ")) <= STANDARD for _, s in rows)):
        print(good.stdout)
        raise SystemExit("axiom reports or signature checks failed")
    print(good.stdout, end="")
    count = len(re.findall(r"^theorem ", audit, re.M))
    if count != 15:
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
    body += "end TwosCheck\n"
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

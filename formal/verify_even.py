#!/usr/bin/env python3
"""Check the all-admissible-orders extension and its altered signatures."""
from collections import Counter
import json
from pathlib import Path
import re
import tempfile
from verify_twos import STANDARD, theorem_names, run

CHANGES = [
    ("arithmetic", "t*(t+2)", "t*(t+1)"),
    ("arithmetic", "t*((d+1)/t) ≤ d+1", "t*((d+1)/t) ≤ d"),
    ("construct", "Even d", "Odd d"),
    ("construct", "11*s", "10*s"),
    ("construct", "s*(s-1)", "s*s"),
    ("threshold", "142 ≤ d", "140 ≤ d"),
    ("threshold", "((d+1)/11)", "(d/11)"),
    ("vertices", "+1", "+2"),
    ("localCount", "= #(hits P x)", "= #(hits P x)+1"),
    ("noLoops", "x ∉ partners", "x ∈ partners"),
    ("symmetry", "x y = colour", "x y ≠ colour"),
    ("degrees", "y ≠ x", "y = x"),
    ("degrees", "= d", "= d+1"),
    ("omitted", "¬ Twos.Rainbow", "Twos.Rainbow"),
    ("orderNecessary", "= m*d+1", "= m*d"),
    ("parityNecessary", "Even m", "Odd m"),
    ("parityNecessary", ": Even d", ": Odd d"),
    ("evenDegree", "142 ≤ d", "141 ≤ d"),
    ("evenDegree", "Even d", "Odd d"),
    ("criterion", "1705 ≤ n", "1681 ≤ n"),
    ("criterion", "→ Fin 12", "→ Fin 11"),
    ("criterion", " = d)", " = d+1)"),
    ("criterion", "i.1 ≠ j.1", "i.1 = j.1"),
    ("criterion", "k.1 ≠ l.1", "k.1 = l.1"),
    ("criterion", "¬ (i = k ∧ j = l)", "i = k ∧ j = l"),
    ("criterion", "¬ (i = l ∧ j = k)", "i = l ∧ j = k"),
    ("criterion", "f (v i) (v j) = f", "f (v i) (v j) ≠ f"),
    ("criterion", "n % 24", "n % 12"),
    ("criterion", "n % 24 = 1", "n % 24 = 0"),
]


def main():
    proof = Path("TwosEven.lean").read_text(encoding="utf-8")
    audit = Path("TwosEvenAudit.lean").read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", proof + audit):
        raise SystemExit("inspect proof source before continuing")
    names = theorem_names(proof)
    if len(names) != 41 or len(set(names)) != len(names):
        raise SystemExit("public theorem inventory changed")
    good = run("TwosEvenAudit.lean")
    rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                      good.stdout)
    if (good.returncode or [k for k, _ in rows] != names
            or any(s and not set(s.split(", ")) <= STANDARD for _, s in rows)):
        print(good.stdout)
        raise SystemExit("axiom reports or signature checks failed")
    print(good.stdout, end="")
    count = len(re.findall(r"^theorem ", audit, re.M))
    if count != 13:
        raise SystemExit("signature inventory changed")
    print(f"Checked {len(rows)} axiom reports and {count} positive signatures")
    body = audit[:audit.index("theorem arithmetic ")]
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
    body += "end EvenCheck\n"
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

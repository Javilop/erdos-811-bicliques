"""Positive and negative controls for the K(4,5) certificate."""
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch
import four_five as ff
import repairs as rp


def reject(f,*args,pattern="Failed K(4,5) certificate."):
    try:
        f(*args)
    except ArithmeticError as exc:
        if not str(exc).startswith(pattern):
            raise
        return
    raise RuntimeError("An altered check did not fail as expected.")


def run():
    s = Path(__file__).parents[1].joinpath("paper.tex").read_text()
    for data in (r"n\ge1601", r"n\equiv1\pmod{40}", r"-2/(uv)", r"1763580", r"864",
                 r"(16,15)", r"4845,\qquad77520,\qquad284715,\qquad233118,\qquad14688"):
        ff.check(data in s)
    for i in (0,5,18,19):
        t = deepcopy(ff.T)
        t[i][i] = 0
        with patch.object(ff,"T",t):
            reject(ff.verify)
    for i in (0,9,17):
        # The wrong distinguished group leaves a repairable rectangle.
        with patch.object(ff,"H",i):
            reject(ff.verify,pattern="Forbidden projection on ")
    with patch.object(rp,"field",lambda p,q: None):
        reject(rp.field_model)
    for d in (78,81):
        reject(rp.graph,d)
    e = rp.graph(82)
    e[0][1] = e[0][0]
    reject(rp.audit,82,e)
    e = rp.graph(80)
    e[19].pop()
    reject(rp.audit,80,e)
    e = rp.graph(84)
    e[0][0],e[3][0] = e[3][0],e[0][0]
    reject(rp.audit,84,e)
    print("K(4,5) article data matched. Rejected 13 alterations.")


if __name__ == "__main__":
    run()

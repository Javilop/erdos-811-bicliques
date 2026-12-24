# Latin squares and four rainbow bicliques

**Javi Lopez · 24 December 2026**

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean statements](formal/Bicliques.lean) · [Finite checks](checks) · [Main article](../../paper.pdf)

## What is proved

Each row gives arbitrarily large balanced edge colourings of the complete graph on md + 1 vertices, avoiding a rainbow copy of the indicated graph. The parameter t runs through all nonnegative integers.

| Target | m | Degree d of each colour | First order | Lean theorem |
|---|---:|---|---:|---|
| K₂,₅ | 10 | 18t + 8 | 81 | `Bicliques.two_five` |
| K₃,₃ | 9 | 16t + 7 | 64 | `Bicliques.three_three` |
| K₄,₄ | 16 | 30t + 14 | 225 | `Bicliques.four_four` |
| K₂,₉ | 18 | 2t + 322 | 5,797 | `Bicliques.two_nine` |

For K₂,₉ the formal theorem covers every n ≥ 5,797 and proves the precise condition n ≡ 1 modulo 36. For the other three targets we assert the displayed progressions. All four conclusions allow arbitrary vertex lists on each side.

Together with the results in the main article this leaves three pairs outside the combined classification of bicliques, namely K₂,₄, K₃,₄ and K₄,₅. In particular every square biclique is accounted for. The original problem for general graphs remains open.

Theorem 2 gives a necessary condition for an m-edge graph with the balanced rainbow property. For every r < m coprime to m and every symmetric Latin square of order r, an assignment of indices to vertices must realize all r symbols on the edges. This general extension and Lemma 4 are paper arguments. The one-extra-colour construction, its projection for arbitrary endpoint maps and all four concrete counterexamples have Lean proofs.

## Reproducing the checks

Use Python 3.11 or later, Bash, Poppler and either Tectonic or pdfLaTeX. From the repository root run

```bash
sha256sum --check SHA256SUMS
cd supplements/latin
bash checks/build.sh
for file in checks/*.py
do
    python3 -IB "$file"
done
```

The Python checks need only the standard library. The ternary and binary cases check 57,915 and 14,400 arrays respectively, allowing repetitions. For order fifteen the full check covers 1,863,225 rectangles and another program uses translations. The degree checks include an alternative choice of cyclic offsets for order fifteen. For order eighteen the checks reconstruct the 324 entries from the paper, verify the odd cycles for all 153 row pairs and count the ordinary symbols in all 7,438,860 two-by-nine rectangles with distinct row and column indices on each side.

## Lean 4.36.0

Use the pinned toolchain and Mathlib revision. From this directory run

```bash
cd formal
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' *.lean | sort -u)
lake build
bash check.sh
```

- [Latin](formal/Latin.lean) constructs the colouring with one extra colour and proves the projection theorem. [TwoFive](formal/TwoFive.lean), [ThreeThree](formal/ThreeThree.lean) and [FourFour](formal/FourFour.lean) supply the three small obstructions. The order-fifteen proof uses a reduction to 28,125 arrays, independent of the algebraic proof in the paper.
- [Grid](formal/Grid.lean), [Parts](formal/Parts.lean) and [Count](formal/Count.lean) certify the order-eighteen array by partitioning its ordinary symbols into three odd classes for each pair of rows. [Lift](formal/Lift.lean), [Projection](formal/Projection.lean) and [TwoNine](formal/TwoNine.lean) prove the construction and order equivalence.
- [LatinAudit](formal/LatinAudit.lean) and [verify.py](formal/verify.py) check all 105 named proof theorems against the standard axiom list, compare the packed rows with the data, test 20 additional signatures and require 51 altered statements to fail on their proof lines. The last step of [check.sh](formal/check.sh) replays `Bicliques` and its imports with a fresh kernel.

Javi Lopez directed the project. OpenAI Codex (GPT-6) was used extensively for the mathematical work, computation, formal proofs, writing and separate critical readings. No independent human verification is claimed. The [repository licences](../../README.md#authorship-and-reuse) apply.

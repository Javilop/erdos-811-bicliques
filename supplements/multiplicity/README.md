# Avoiding rainbow K₄,₅ and counting rainbow K₃,₄

**Javi Lopez · 24 December 2026**

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [K₃,₄ bound in Lean](formal/Multiplicity.lean) · [Checks](checks) · [Main article](../../paper.pdf)

## Results

**K₄,₅.** For n ≥ 1,601 there exists a balanced 20-colouring of Kₙ with no rainbow K₄,₅ if and only if n ≡ 1 modulo 40. In particular every biclique with both sides of size at least four fails the balanced rainbow property, using the results and references in the [main article](../../paper.pdf) and the [first supplement](../latin/paper.pdf).

**K₃,₄.** Let R count pairs of disjoint sets of sizes three and four with all twelve colours across the two sets. The complete graph has n = 12d + 1 vertices, and every colour has degree d at every vertex.

- For **each positive even d** there is a construction with R = (545/4)d⁶ − (415/8)d⁵ + (15/4)d⁴. In particular R/n⁷ tends to zero. At d = 2 the graph has 25 vertices and 7,120 copies.
- Near the specified Latin square, every such colouring has **at least (110 − o(1))d⁶ copies**. The hypothesis in Theorem 3 is a density assumption on large subsets. In particular it holds after any o(d²) changes to this construction. Under the same hypothesis, R = O(d⁶) forces agreement with the square up to O(d) edge changes after repartitioning.
- Whether one can avoid all rainbow K₃,₄ for arbitrarily large orders remains open. This is a supplement to the biclique work on [Erdős #811](https://www.erdosproblems.com/811).

## Verification guide

For **K₄,₅**, Theorem 1 and Section 2 give a complete computer-assisted proof. Three copies of the polygonal one-factorization on eight points share two special points. The product rule between copies gives [the table](checks/twenty.txt). The finite checks in Lemma 4 identify which pairs of colours can be used together. The repair graphs on the enlarged group use overlapping sets of vertices. Their initial degrees are 80, 82 and 84 in the full colouring, and adding six vertices to the enlarged group and six to each other group gives the induction.

For **K₃,₄** the two sides have different sizes, so 144 labelled injections represent each copy. Section 3 gives the [square](checks/square.txt), its construction from a one-factorization of K₁₂, and three checks. Section 4 adjusts a matching and a single extra vertex. The exact polynomial follows by counting the ordinary copies and those through this vertex separately. Section 5 assigns a permutation to each vertex by Hall's theorem. Just twelve permutations are compatible. The count of twenty ways to complete an incorrect edge of colour 3 gives the lower bound once the number of such edges is estimated.

From this directory use Python 3.11 or later, a C++20 compiler and Bash. The article build uses Poppler and either Tectonic or pdfLaTeX.

```bash
bash checks/build.sh
bash checks/run.sh
```

[four_five.py](checks/four_five.py) verifies the one-entry omissions by disjoint column sets. [double.py](checks/double.py) handles all 1,763,580 pairs of sets with only the distinguished point shared. It also checks examples for all 252 incompatible ordered pairs. [four_five_alt.cpp](checks/four_five_alt.cpp) uses an independent coordinate formula and scans the 75,116,880 rectangles. [repairs.py](checks/repairs.py) verifies the field model and every degree of the first six examples. [controls45.py](checks/controls45.py) tests thirteen alterations, including three incorrect choices of the distinguished group.

[rectangles.py](checks/rectangles.py) prunes forbidden prefixes. [verify.cpp](checks/verify.cpp) scans all 479,001,600 permutations, counts the possible completions of a specified edge directly and checks the square and the two half-groups at each index. [symmetry.py](checks/symmetry.py) checks the finite-field description. [exact.py](checks/exact.py) counts the terms in the inclusion-exclusion formula. [count.cpp](checks/count.cpp) independently recounts all copies for d = 2, 4 and 6. The totals are 7,120, 505,920 and 5,958,360. [controls.py](checks/controls.py) compares the paper with the data and tests 15 deliberate alterations.

## Formal scope

The Lean theorem [K34.all_orders](formal/Multiplicity.lean) constructs balanced colourings at every even degree and bounds the **labelled** rainbow count by 19n⁶, including a version for arbitrary maps covering all colours. The K₄,₅ theorem, the exact polynomial and the local lower bound are proved in the paper with finite checks.

```bash
cd formal
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' *.lean | sort -u)
lake build
bash check.sh
```

The formal proof uses Lean 4.36.0 with the [pinned Mathlib revision](formal/lake-manifest.json). [Square](formal/Square.lean) and [Obstruction](formal/Obstruction.lean) check the square, reducing to three fixed rows. [Halves](formal/Halves.lean) and [Balance](formal/Balance.lean) verify degrees. [Events](formal/Events.lean) and [Projection](formal/Projection.lean) count assignments by the coordinate fixed by a matching edge or by the extra vertex. [Review](formal/Review.lean) and [verify.py](formal/verify.py) test 34 axiom reports, 11 signatures, 29 negative controls and agreement with the displayed data. A fresh kernel replay follows.

Javi Lopez directed the project. OpenAI Codex (GPT-6) was used extensively for the mathematical work, computation, formal proofs, writing and separate critical readings. No independent human verification is claimed. The [repository licences](../../README.md#authorship-and-reuse) apply.

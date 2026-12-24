# Bicliques in balanced edge colourings

**Javi Lopez · 24 December 2026**

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Finite checks](checks) · [Lean 4](formal) · [Builds](https://github.com/Javilop/erdos-811-bicliques/actions) · [Erdős #811](https://www.erdosproblems.com/811)

A balanced colouring of a complete graph gives each vertex the same degree in each colour. For a graph with m edges, the question asks whether every such m-colouring on sufficiently many vertices contains a copy using every colour.

## Combined results

The [supplement on Latin squares](supplements/latin) proves four additional negative cases with complete Lean proofs, namely K₂,₅, K₃,₃, K₄,₄ and K₂,₉. This settles the remaining square bicliques. Among Kₐ,ₐ with a ≥ 1, exactly K₁,₁ and K₂,₂ have the property.

The second supplement also excludes **K₄,₅**. The combined results leave only **K₂,₄ and K₃,₄** outside the classification of bicliques given here. The original characterization for all graphs remains open.

[Supplement PDF](supplements/latin/paper.pdf) · [Theorem statements](supplements/latin/formal/Bicliques.lean) · [Reproduction guide](supplements/latin/README.md#reproducing-the-checks)

### Avoiding rainbow K₄,₅ and counting rainbow K₃,₄

The [second supplement](supplements/multiplicity) proves that for n ≥ 1,601 a balanced 20-colouring of Kₙ with no rainbow K₄,₅ exists exactly when n ≡ 1 modulo 40. The proof uses a table constructed over the field of seven elements and verifies which repairs can share vertices. Every biclique with both sides of size at least four now has a negative answer.

For K₃,₄ the same supplement gives balanced colourings at every admissible order with O(n⁶) rainbow copies. Its exact formula counts unlabelled copies. Near the specified Latin square the exponent is optimal. The existence question for a single copy in unrestricted colourings remains open.

[Paper](supplements/multiplicity/paper.pdf) · [Lean bound for labelled injections](supplements/multiplicity/formal/Multiplicity.lean) · [Checks and scope](supplements/multiplicity/README.md#verification-guide)

## Main article

For the following bicliques there are arbitrarily large balanced colourings **avoiding** the requested rainbow copy. We use a ≤ b.

| Smaller side a | Excluded larger sides b |
|---|---|
| 2 | 6, 7, 8 and all b ≥ 10 |
| 3 | All b ≥ 5 |
| 4 | All b ≥ 6 |
| 5 or more | All b ≥ a |

The proofs include the previously known instances specified in the introduction. For **each** excluded pair, the paper gives examples at every sufficiently large admissible order. An order n = md + 1 is admissible if d is a positive integer and nd is even.

Stars, K₂,₂ and K₂,₃ have the property. The two supplements cover five of the seven pairs left by the main article. For K₂,₉ and K₄,₅ they include every sufficiently large admissible order. For the other three they give unbounded progressions of orders.

For the octahedron K₂,₂,₂ we prove in Lean that for n ≥ 1705 a balanced 12-colouring avoiding a rainbow copy exists exactly when n ≡ 1 modulo 24. This completes the equal tripartite family Kₐ,ₐ,ₐ using the earlier results cited in the paper. Only the triangle has the property.

The work builds on the [two papers by 6l5uar](https://github.com/6l5uar/erdos-811/tree/ded387a96ee321762f722434760ebe228e4675a5/paper) and the [earlier density and multipartite results](https://github.com/Javilop/erdos-811-balanced-rainbow/tree/32729b2f576212ea1731a9d7a8f3bf5c2b7d4151). See the paper for precise attribution and the distinction between new cases and alternative proofs.

## Reproducing the calculations

Use Linux with Bash, Python 3.11 or later with assertions enabled, and C11 and C++20 compilers with support for 128-bit integers. All Python checks use only the standard library. The manuscript also needs Poppler and either Tectonic or pdfLaTeX with the packages listed in [the workflow](.github/workflows/check.yml). Run from the repository root.

```bash
sha256sum --check SHA256SUMS
bash checks/build.sh
for name in twos_expand two_78 orders large wide_bounds wide_dual even_all even_dual odd_all odd_dual
do
    python3 -IB "checks/$name.py"
done
bash checks/core.sh
```

The document check builds in a temporary directory. The expansion test reads the octahedron matrix from the article, tries all 665,280 injections and expands the construction at order 1585. The small-group programs check the combinatorial reductions and sample degree counts. The finite computations for the smaller sides use 92, 62, 57 and 37 starters respectively. The core script also checks six square cases and compares the degree histograms needed by the side-five occupancy estimates. The larger grouping estimates use two independent implementations of a rational recursion, one by mixtures and one by duality.

The 57 additional even-product inequalities and 22 odd-product inequalities are evaluated in exact rationals. The following three cases also require enumeration. Check the three Latin squares and the 1,059,588, 22,561,158 and 186,282,046 normalized row lists for K₇,₁₅, K₇,₁₇ and K₉,₁₁ respectively.

```bash
WIDE_JOBS=4 bash checks/odd.sh
```

The longest part is the following exhaustive test. It uses four processes here. Set WIDE_JOBS to a value from 1 to 32 that suits the host. Allow several CPU hours, with most of the time spent on K₉,₁₀.

```bash
WIDE_JOBS=4 bash checks/wide.sh
```

This checks 26 unequal pairs with smaller side at least six. It validates the starters, tests controls, runs all slices and checks the combined coverage against a calculation by Burnside's lemma. The 870,080,926 affine orbits are counted without ties, whereas largest-gap normalization may test more than one representative per orbit.

There is also a slower independent implementation. It chooses the least representative under the full affine action, verifies the orbit counts and works with the equations in a different elimination order. Running it without arguments covers every pair. To select a single case pass the two side sizes as arguments, for example `8 12`. This extra replay is outside the workflow. A full local run on 24 December 2026 agreed with the 26 orbit counts and checked all 870,080,926 representatives.

```bash
c++ -O3 -std=c++20 checks/wide_alt.cpp -o /tmp/bicliques-alt
/tmp/bicliques-alt < checks/wide_starters.txt
```

All finite exclusions are used with the corresponding written proofs of the reductions. The programs do not use a solver or depend on stochastic searches for the supplied finite witnesses.

## Lean scope

See the [original family](formal/TWOS.md) and [admissible-order extension](formal/TWOS-EVEN.md) for precise statements, the construction and audit procedure. The version is Lean 4.36.0 with the dependency revisions in the manifest. With this toolchain active, run the following in a fresh checkout.

```bash
cd formal
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3} $1 == "import" && $2 ~ /^Mathlib\./ {print $2}' *.lean | sort -u)
lake build
bash check-even.sh
python3 -IB even_smoke.py
```

In the main article the formal proof covers the octahedron theorem. The checks include axiom reports, statement tests, deliberate false variants and a fresh kernel replay of TwosEven with its imports. The other results of the main article use the mathematical arguments in the paper with finite checks as specified there.

## Authorship and reuse

Javi Lopez directed the project. OpenAI Codex (GPT-6) was used extensively for the mathematical work, computation, formal proofs, writing and separate critical readings. No independent human verification is claimed.

The [MIT licence](LICENSE) applies to original software and the [Creative Commons Attribution 4.0 licence](LICENSE-DATA) to the manuscript, notes and data where applicable.

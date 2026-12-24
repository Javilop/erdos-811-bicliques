# A balanced 12-colouring with no rainbow K₂,₂,₂

[Twos.lean](Twos.lean) gives a complete Lean proof for every integer s ≥ 12. The vertex count is 12s(s−1)+1. Every vertex has exactly s(s−1) neighbours in each colour. The first instance has 1,585 vertices and degree 132 in each colour.

Read `Twos.balanced_without_rainbow` near the end of the file. The statement spells out the three requirements using only finite types, cardinalities and equalities. A symmetric function on ordered vertex pairs specifies the complete-graph colouring. The degree condition ignores the diagonal. The pattern vertices are pairs of a part in Fin 3 and a position in Fin 2. For every injective placement, two edges between different parts have equal colour. The conclusion excludes both ways in which the unordered edges could coincide.

`Twos.arbitrarily_large` supplies such a graph past any prescribed order. The parameterized theorem concerns the displayed sequence of orders. The [extension to all large admissible orders](TWOS-EVEN.md) uses directed incidences of an auxiliary graph. Both results concern the K₂,₂,₂ case of Erdős #811.

## Proof map

| Declarations | Content |
| --- | --- |
| `Q`, `symmQ`, `selfQ`, `permQ` | Each row of the symmetric matrix contains every colour once after assigning the diagonal colour 11. |
| `all_scans`, `sorted_missing`, `quotient_exclusion` | The twelve cross edges of three labelled pairs always omit at least one of the eleven ordinary colours. |
| `Vertex`, `gate`, `bridge`, `internal`, `colour` | The actual construction on a disjoint sum of groups, including the exceptional vertices. |
| `bridge_outer`, `bridge_hub`, `within_hub`, `balanced` | The gate changes and the changes inside the cliques cancel for each colour individually. |
| `narrow`, `Rainbow.injective_projection` | Two common neighbours would require two edges of the special colour if two pattern vertices projected to the same group. |
| `Rainbow.every`, `original`, `no_rainbow` | A rainbow copy would use every ordinary colour on an unchanged edge. This contradicts the quotient certificate. |
| `size_exact`, `numbered_balance`, `collision` | Transport to Fin (12s(s−1)+1), preserving each degree and the repeated-colour conclusion. |

## How the computation enters

The matrix is packed with the leftmost entry in the least significant hexadecimal digit. [TwosAudit.lean](TwosAudit.lean) prints the matrix as decimal lists and checks all 144 positions against the packed version. The diagonal is 11 throughout the formalization.

Each label triple consists of three pairs (a,b), (c,d), (e,f). The search orders each pair and requires a ≤ c ≤ e. Allowing repeated labels gives 106,470 tests. Each test forms the bitwise union of the colours of all twelve cross edges. The low eleven bits cannot all be set. Lean proves that the search covers every assignment by sorting each pair and reordering the three parts, using symmetry to reverse edges. The computation is checked with `decide +kernel`. Python and the histogram of unlabelled copies are independent checks and are unnecessary for this proof.

The construction uses eleven groups of s(s−1) vertices and one distinguished group of s(s−1)+1 vertices. The latter is the disjoint sum of eleven s-sets and s(s−12)+1 spare vertices. The colouring on this vertex type is explicit. Only the arbitrary renumbering of this type by the initial segment of the natural numbers uses a noncomputable equivalence.

## Reproduction

Use Lean and Mathlib 4.36.0 with Python 3.10 or later. Run the following in the directory containing the Lean files.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' Twos.lean | sort -u)
lake build TwosAudit
bash check-twos.sh
```

[verify_twos.py](verify_twos.py) checks 51 public theorem axiom reports from the proof and one for the decimal display. Only subsets of propositional extensionality, classical choice and quotient soundness are allowed. The client also checks the matrix and 14 proof signatures. Thirty altered signatures must each fail by a type mismatch on their proof line. The final replay checks the proof module and its imports from an empty kernel environment.

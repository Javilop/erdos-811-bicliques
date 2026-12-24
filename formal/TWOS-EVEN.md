# Every sufficiently large admissible order for K₂,₂,₂

For every n ≥ 1705, a balanced 12-colouring of Kₙ without a rainbow K₂,₂,₂ exists **if and only if n ≡ 1 modulo 24**. The order criterion, `TwosEven.admissible_orders`, is the last theorem in [TwosEven.lean](TwosEven.lean). It is stated directly in terms of finite vertex sets, unordered edge colours, degrees and the six pattern vertices. The threshold is sufficient. No claim is made that it is optimal.

The main implication is `TwosEven.every_even_degree`. It covers the complete graph on 12d+1 vertices for each even d ≥ 142. Each vertex has exactly d neighbours of every colour. Conversely a balanced colouring with common degree d must have n = 12d+1, an odd order. The sum of the degrees of one colour is nd and is even by the handshake lemma. Thus d must be even. This necessity argument does not use the forbidden configuration.

## Construction

Set s = ⌊(d+1)/11⌋. Then 11s ≤ d+1 and d ≤ s(s−1). Indeed s ≥ 13 and d+1 < 11(s+1), while s(s−1) ≥ 12s. Choose any d/2 distinct unordered pairs on s labels and take both orientations of each pair. The resulting set of d directed incidences indexes each ordinary group.

As in the [original family](TWOS.md), the distinguished group has d+1 vertices. It contains eleven disjoint s-sets, one per ordinary group. For every directed incidence from u to v, change the edge from its ordinary-group vertex to u in the corresponding s-set to colour 11. Recolour the underlying unordered edge inside that s-set to the colour of the quotient edge joining the two groups.

The important count is local. For a distinguished vertex u, its outgoing incidences correspond bijectively to the internal edges changed at u. The changes cancel for each colour individually. The auxiliary graph may have different degrees at different vertices. In the formal proof, `partners_card`, `bridge_hub` and `within_hub` establish this cancellation. The ordinary-group balance is `bridge_outer`.

The ordinary colours visible from one vertex to a fixed group are still restricted to at most one. A rainbow copy would project injectively and use every ordinary colour in the quotient. The proof reuses the fully checked exclusion certificate from [Twos.lean](Twos.lean). The file [TwosEven.lean](TwosEven.lean) imports that proof and gives a separate construction.

## Checks

From the directory with the Lean files, use Lean and Mathlib 4.36.0 and Python 3.10 or later.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' Twos.lean | sort -u)
lake build TwosAudit TwosEvenAudit
bash check-even.sh
python3 -B even_smoke.py
```

The two clients check 93 axiom reports, including 92 proof theorems and the decimal matrix check. There are 28 positive checks and 59 deliberately changed signatures. A mutation must fail with a type mismatch on the proof line. Fresh replay of TwosEven covers both proof modules and their imports.

The independent expansion test checks degrees and the projection condition at d = 142, 154 and 158, where the auxiliary degrees vary. Redirecting one incidence in the first example produces a degree defect. The test at d = 140 only checks that the specified choice of s fails the capacity condition.

The formal construction and the admissibility criterion here are specific to K₂,₂,₂. The arithmetic bound `sufficient_capacity` and the parity argument are stated more generally.

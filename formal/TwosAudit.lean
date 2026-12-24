import Twos

/-!
Independent checks of the displayed matrix, construction and theorem
signatures. The proof module does not import this client.
-/

namespace TwosCheck
open Twos Finset
set_option autoImplicit false

-- The diagonal is 11. All other entries follow the display in the article.
def display : List (List ℕ) :=
  [[11, 3, 7, 10, 0, 4, 6, 2, 9, 5, 1, 8],
   [3, 11, 4, 2, 6, 9, 10, 1, 5, 7, 8, 0],
   [7, 4, 11, 9, 1, 3, 2, 6, 0, 8, 10, 5],
   [10, 2, 9, 11, 7, 5, 3, 8, 1, 6, 0, 4],
   [0, 6, 1, 7, 11, 8, 5, 4, 10, 2, 9, 3],
   [4, 9, 3, 5, 8, 11, 1, 0, 2, 10, 6, 7],
   [6, 10, 2, 3, 5, 1, 11, 7, 8, 0, 4, 9],
   [2, 1, 6, 8, 4, 0, 7, 11, 3, 9, 5, 10],
   [9, 5, 0, 1, 10, 2, 8, 3, 11, 4, 7, 6],
   [5, 7, 8, 6, 2, 10, 0, 9, 4, 11, 3, 1],
   [1, 8, 10, 0, 9, 6, 4, 5, 7, 3, 11, 2],
   [8, 0, 5, 4, 3, 7, 9, 10, 6, 1, 2, 11]]

theorem display_matches : ∀ i j : Fin 12,
    (Q i j).val = ((display[i.val]?).getD [])[j.val]?.getD 99 := by decide +kernel

variable {s : ℕ}

theorem diagonalEntry (i : G) : Q i i = star :=
  selfQ i

theorem row (i c : G) : ∃ j, ∀ k, Q i k = c ↔ k = j :=
  permQ i c

theorem quotient (x y z : Part) :
    ∃ c : Fin 11, Avoid x y c ∧ Avoid x z c ∧ Avoid y z c :=
  quotient_exclusion x y z

theorem degrees (hs : 12 ≤ s) (x : Vertex s) (c : Fin 12) :
    #(univ.filter fun y => y ≠ x ∧ colour x y = c) = s*(s-1) :=
  balanced hs x c

theorem gateChange (hs : 12 ≤ s) (x : Outer s) (c : G) :
    (∑ y : Hub s, hit c (bridge x y)) =
      (degree s:ℤ)*hit c (Q x.1.castSucc star) + hit c star :=
  bridge_outer hs x c

theorem cliqueChange (hs : 12 ≤ s) (x : Hub s) (c : G) :
    (∑ y : Hub s, hit c (internal x y)) = ((degree s:ℤ)+1)*hit c star -
      ((s-1:ℕ):ℤ)*changeAt c (tag x) :=
  within_hub hs x c

theorem narrowRule (x y : Vertex s) (h : colour x y ≠ star) :
    colour x y = ordinary x (project y) :=
  narrow x y h

theorem quotientRule (x y : Vertex s) (sep : project x ≠ project y)
    (h : colour x y ≠ star) : colour x y = Q (project x) (project y) :=
  original x y sep h

theorem projection (v : Node → Vertex s) (h : Rainbow colour v) :
    Function.Injective (fun i => project (v i)) :=
  h.injective_projection

theorem eliminated (v : Node → Vertex s) : ¬ Rainbow colour v :=
  no_rainbow v

theorem vertices (hs : 12 ≤ s) : Fintype.card (Vertex s) = 12*s*(s-1)+1 :=
  size_exact hs

theorem repeated (hs : 12 ≤ s) (v : Fin 3 × Fin 2 → Fin (12*s*(s-1)+1)) :
    ∃ i j k l : Fin 3 × Fin 2, i.1 ≠ j.1 ∧ k.1 ≠ l.1 ∧
      ¬ (i = k ∧ j = l) ∧ ¬ (i = l ∧ j = k) ∧
      painted hs (v i) (v j) = painted hs (v k) (v l) :=
  collision hs v

theorem full (s : ℕ) (hs : 12 ≤ s) :
    ∃ f : Fin (12*s*(s-1)+1) → Fin (12*s*(s-1)+1) → Fin 12,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = s*(s-1)) ∧
      (∀ v : Fin 3 × Fin 2 → Fin (12*s*(s-1)+1), Function.Injective v →
        ∃ i j k l : Fin 3 × Fin 2, i.1 ≠ j.1 ∧ k.1 ≠ l.1 ∧
          ¬ (i = k ∧ j = l) ∧ ¬ (i = l ∧ j = k) ∧
          f (v i) (v j) = f (v k) (v l)) :=
  balanced_without_rainbow s hs

theorem unbounded (N : ℕ) :
    ∃ n d : ℕ, N < n ∧ n = 12*d+1 ∧ 0 < d ∧
      ∃ f : Fin n → Fin n → Fin 12,
        (∀ x y, f x y = f y x) ∧
        (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
        (∀ v : Fin 3 × Fin 2 → Fin n, Function.Injective v →
          ∃ i j k l : Fin 3 × Fin 2, i.1 ≠ j.1 ∧ k.1 ≠ l.1 ∧
            ¬ (i = k ∧ j = l) ∧ ¬ (i = l ∧ j = k) ∧
            f (v i) (v j) = f (v k) (v l)) :=
  arbitrarily_large N

end TwosCheck

#print axioms Twos.symmQ
#print axioms Twos.selfQ
#print axioms Twos.permQ
#print axioms Twos.raw_lt
#print axioms Twos.all_scans
#print axioms Twos.atLeast_spec
#print axioms Twos.sorted_missing
#print axioms Twos.omission
#print axioms Twos.bit_omits
#print axioms Twos.binary
#print axioms Twos.square_omits
#print axioms Twos.checked
#print axioms Twos.Avoid.swap
#print axioms Twos.Excluded.first
#print axioms Twos.Excluded.last
#print axioms Twos.sorted_parts
#print axioms Twos.sorted
#print axioms Twos.Avoid.restore
#print axioms Twos.quotient_exclusion
#print axioms Twos.size_identity
#print axioms Twos.size_hub
#print axioms Twos.size_vertex
#print axioms Twos.not_star
#print axioms Twos.internal_symm
#print axioms Twos.symmetric
#print axioms Twos.diagonal
#print axioms Twos.narrow
#print axioms Twos.original
#print axioms Twos.row_total
#print axioms Twos.weighted
#print axioms Twos.sum_outer
#print axioms Twos.bridge_outer
#print axioms Twos.bridge_delta
#print axioms Twos.sum_gates
#print axioms Twos.bridge_hub
#print axioms Twos.internal_delta
#print axioms Twos.sum_tag
#print axioms Twos.within_hub
#print axioms Twos.total
#print axioms Twos.balance_of_total
#print axioms Twos.balanced
#print axioms Twos.edge_count
#print axioms Twos.Rainbow.every
#print axioms Twos.third_part
#print axioms Twos.Rainbow.injective_projection
#print axioms Twos.no_rainbow
#print axioms Twos.size_exact
#print axioms Twos.numbered_balance
#print axioms Twos.collision
#print axioms Twos.balanced_without_rainbow
#print axioms Twos.arbitrarily_large
#print axioms TwosCheck.display_matches

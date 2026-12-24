import Bicliques

open Finset
namespace LatinCheck
set_option autoImplicit false

theorem diagonalEntry : ∀ i : Fin 18, K29.Q i i = 17 :=
  K29.selfQ

theorem rowLaw : ∀ i c : Fin 18, ∃ j, ∀ k, K29.Q i k = c ↔ k = j :=
  K29.permQ

theorem classSize : ∀ x y : Fin 18, x ≠ y → ∀ a : Fin 3,
    #(univ.filter fun i : Fin 17 => K29.part x y i.castSucc = a) % 2 = 1 :=
  K29.odd_labels

theorem classLaw : ∀ x y z : Fin 18,
    K29.part x y (K29.Q x z) = K29.part x y (K29.Q y z) :=
  K29.same_part

theorem noCover (X : Fin 2 → Fin 18) (Z : Fin 9 → Fin 18) (hx : X 0 ≠ X 1)
    (cover : ∀ c : Fin 17, ∃ e : Fin 2 × Fin 9, K29.Q (X e.1) (Z e.2) = c.castSucc) : False :=
  K29.not_cover X Z hx cover

theorem room (d : ℕ) (large : 322 ≤ d) (parity : Even d) :
    Nonempty (K29.Plan d ((d+1)/17)) :=
  K29.plan_large large parity

theorem sumRule {d s : ℕ} (P : K29.Plan d s) (x : K29.Vertex P) (c : Fin 18) :
    (∑ y, K29.hit c (K29.colour P x y)) = (d:ℤ)+K29.hit c 17 :=
  K29.total P x c

theorem projected {d s : ℕ} (P : K29.Plan d s)
    (x : Fin 2 → K29.Vertex P) (z : Fin 9 → K29.Vertex P)
    (inj : Function.Injective (K29.paint P x z)) :
    Function.Injective (K29.project ∘ x) ∧ Function.Injective (K29.project ∘ z) :=
  K29.projected inj

theorem restored {d s : ℕ} (P : K29.Plan d s)
    (x : Fin 2 → K29.Vertex P) (z : Fin 9 → K29.Vertex P)
    (inj : Function.Injective (K29.paint P x z)) (c : Fin 17) :
    ∃ e : Fin 2 × Fin 9, K29.Q (K29.project (x e.1)) (K29.project (z e.2)) = c.castSucc :=
  K29.projected_cover inj c

theorem cyclicSymmetry {r d t : ℕ} (L : Latin.Square r)
    (x y : Fin r × Fin (d+2*t+1)) : L.colour (d:=d) (t:=t) x y = L.colour (d:=d) (t:=t) y x :=
  L.symmetric x y

theorem cyclicBalance {r d t : ℕ} (L : Latin.Square r) (fit : r*(2*t+1) = d+1)
    (p : Fin ((r+1)*d+1)) (c : Fin (r+1)) :
    #(univ.filter fun q => q ≠ p ∧ L.painted (d:=d) (t:=t) fit p q = c) = d :=
  L.numbered_balance (d:=d) (t:=t) fit p c

theorem latinProjection {r d t : ℕ} (L : Latin.Square r)
    {V E : Type} [Fintype E] (fit : r*(2*t+1) = d+1)
    (edges : Fintype.card E = r + 1) (a b : E → V)
    (f : V → Fin ((r+1)*d+1))
    (inj : Function.Injective fun e => L.painted (d:=d) (t:=t) fit (f (a e)) (f (b e))) :
    ∃ g : V → Fin r, ∀ c : Fin r, ∃ e, L.entry (g (a e)) (g (b e)) = c :=
  L.projection (d:=d) (t:=t) fit edges a b f inj

theorem ternary (x : Fin 2 → Fin 9) (z : Fin 5 → Fin 9)
    (all : ∀ c : Fin 9, ∃ p : Fin 2 × Fin 5, K25.plus (x p.1) (z p.2) = c) : False :=
  K25.obstruction x z all

theorem binary (x z : Fin 3 → Fin 8)
    (all : ∀ c : Fin 8, ∃ p : Fin 3 × Fin 3, K33.plus (x p.1) (z p.2) = c) : False :=
  K33.obstruction x z all

theorem two_nine (n : ℕ) (large : 5797 ≤ n) :
    (∃ (d : ℕ) (f : Fin n → Fin n → Fin 18),
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ (x : Fin 2 → Fin n) (z : Fin 9 → Fin n),
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l))) ↔ n % 36 = 1 :=
  Bicliques.two_nine n large

theorem three_three (d : ℕ) (residue : d % 16 = 7) :
    ∃ f : Fin (9*d+1) → Fin (9*d+1) → Fin 9,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ x z : Fin 3 → Fin (9*d+1),
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l)) :=
  Bicliques.three_three d residue

theorem two_five (d : ℕ) (residue : d % 18 = 8) :
    ∃ f : Fin (10*d+1) → Fin (10*d+1) → Fin 10,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ (x : Fin 2 → Fin (10*d+1)) (z : Fin 5 → Fin (10*d+1)),
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l)) :=
  Bicliques.two_five d residue

theorem orderFifteen (x z : Fin 4 → Fin 15)
    (all : ∀ c : Fin 15, ∃ p : Fin 4 × Fin 4, K44.add (x p.1) (z p.2) = c) : False :=
  K44.obstruction x z all

theorem finiteCheck : ∀ x : Fin 15, ∀ a b c : Fin 5, ∀ d : Fin 15,
    K44.mask x a b c d < 32767 :=
  K44.checked

theorem four_four (d : ℕ) (residue : d % 30 = 14) :
    ∃ f : Fin (16*d+1) → Fin (16*d+1) → Fin 16,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ x z : Fin 4 → Fin (16*d+1),
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l)) :=
  Bicliques.four_four d residue

end LatinCheck

#print axioms K29.symmQ
#print axioms K29.selfQ
#print axioms K29.permQ
#print axioms K29.raw_lt
#print axioms K29.not_star
#print axioms K29.row_total
#print axioms K29.weighted
#print axioms K29.balance_of_total
#print axioms K29.odd_labels
#print axioms K29.same_part
#print axioms K29.subtotal
#print axioms K29.not_cover
#print axioms K29.sufficient_capacity
#print axioms K29.mem_up
#print axioms K29.mem_back
#print axioms K29.back_card
#print axioms K29.back_disjoint
#print axioms K29.up_card
#print axioms K29.exists_plan
#print axioms K29.plan_large
#print axioms K29.size_hub
#print axioms K29.size_vertex
#print axioms K29.endpoints
#print axioms K29.at_gate
#print axioms K29.partners_card
#print axioms K29.reciprocal
#print axioms K29.same_tag
#print axioms K29.loopless
#print axioms K29.internal_symm
#print axioms K29.symmetric
#print axioms K29.diagonal
#print axioms K29.narrow
#print axioms K29.original
#print axioms K29.sum_outer
#print axioms K29.bridge_outer
#print axioms K29.bridge_delta
#print axioms K29.bridge_hub
#print axioms K29.internal_delta
#print axioms K29.within_hub
#print axioms K29.total
#print axioms K29.balanced
#print axioms K29.numbered_balance
#print axioms K29.reversal_even
#print axioms K29.handshake
#print axioms K29.size_necessary
#print axioms K29.parity_necessary
#print axioms K29.distinct_group
#print axioms K29.external_star
#print axioms K29.extends_at
#print axioms K29.covers
#print axioms K29.projected
#print axioms K29.projected_cover
#print axioms K29.no_rainbow
#print axioms K29.collision
#print axioms K29.every_even_degree
#print axioms K29.admissible_orders
#print axioms Latin.shift_injective
#print axioms Latin.dest_card
#print axioms Latin.no_self
#print axioms Latin.reverse
#print axioms Latin.Square.symmetric
#print axioms Latin.Square.degree_ordinary
#print axioms Latin.Square.size_vertex
#print axioms Latin.Square.degree_last
#print axioms Latin.Square.balanced
#print axioms Latin.Square.numbered_balance
#print axioms Latin.Square.ordinary
#print axioms Latin.Square.projection
#print axioms Latin.Square.excluded
#print axioms K25.swap
#print axioms K25.solve
#print axioms K25.three
#print axioms K25.lines
#print axioms K25.obstruction
#print axioms K25.all_orders
#print axioms K25.unbounded
#print axioms K33.swap
#print axioms K33.solve
#print axioms K33.four
#print axioms K33.planes
#print axioms K33.obstruction
#print axioms K33.all_orders
#print axioms K33.unbounded
#print axioms K44.swap
#print axioms K44.solve
#print axioms K44.checked
#print axioms K44.projection
#print axioms K44.fiber
#print axioms K44.shape
#print axioms K44.represented
#print axioms K44.fourth
#print axioms K44.transport
#print axioms K44.onto
#print axioms K44.zeros
#print axioms K44.split
#print axioms K44.arranged
#print axioms K44.member_col
#print axioms K44.member_mask
#print axioms K44.obstruction
#print axioms K44.all_orders
#print axioms K44.unbounded
#print axioms Bicliques.two_nine
#print axioms Bicliques.three_three
#print axioms Bicliques.two_five
#print axioms Bicliques.four_four

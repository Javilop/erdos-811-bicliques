import Multiplicity

open Finset
open K34
namespace Check34
set_option autoImplicit false

theorem diagonalEntry : ∀ i, L i i = 3 :=
  K34.diag

theorem symmetryLaw : ∀ i j, L i j = L j i :=
  K34.swap

theorem latinLaw : ∀ i c, ∃ j, ∀ k, L i k = c ↔ k = j :=
  K34.latin

theorem rawMask : ∀ a b c d : Fin 12, cover a b c d < 4095 :=
  K34.limit

theorem noCover (X : Fin 3 → G) (Y : Fin 4 → G) :
    ¬ (∀ h : G, ∃ i j, L (X i) (Y j) = h) :=
  K34.obstruct X Y

theorem mateSwap : ∀ i, partner (partner i) = i :=
  K34.invol

theorem shiftVertex (i : P) (c : G) :
    (∑ j : P, hit c (shifted i j)) + hit c (hue i) = 2 + hit c 3 :=
  K34.special i c

theorem uniform (t : ℕ) (x : V t) (h : G) :
    #(univ.filter fun y => y ≠ x ∧ colour x y = h) = 2*t :=
  K34.balance x h

theorem outsideCount (i : Place) : Fintype.card {k // k ≠ i} = 6 :=
  K34.outside i

theorem projection (t : ℕ) (x y : V t) (hx : x ≠ none) (hy : y ≠ none) (hz : y ≠ mate x) :
    colour x y = L (root x) (root y) :=
  K34.clean x y hx hy hz

theorem upper (d : ℕ) (even : Even d) :
    ∃ f : Fin (12*d+1) → Fin (12*d+1) → Fin 12,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      #(maps f) ≤ 19*(12*d+1)^6 ∧
      #(copies f) ≤ 19*(12*d+1)^6 :=
  K34.all_orders d even

end Check34

#print axioms K34.swap
#print axioms K34.diag
#print axioms K34.latin
#print axioms K34.relabel
#print axioms K34.surj
#print axioms K34.start
#print axioms K34.finish
#print axioms K34.limit
#print axioms K34.included
#print axioms K34.within
#print axioms K34.move
#print axioms K34.obstruct
#print axioms K34.invol
#print axioms K34.paired
#print axioms K34.fixed
#print axioms K34.flip
#print axioms K34.base
#print axioms K34.hub
#print axioms K34.special
#print axioms K34.symmetry
#print axioms K34.loop
#print axioms K34.total
#print axioms K34.balance
#print axioms K34.size
#print axioms K34.agree
#print axioms K34.outside
#print axioms K34.event_size
#print axioms K34.union_bound
#print axioms K34.clean
#print axioms K34.covered
#print axioms K34.few
#print axioms K34.degree
#print axioms K34.below
#print axioms K34.all_orders

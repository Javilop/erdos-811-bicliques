module

public import Square
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.EquivFin

/-! Twenty-four half-groups. In each layer the matching changes one
edge per pair of specified halves. The values at the hub are tied
to the old colours of the paired positions. -/
@[expose] public section
namespace K34
set_option autoImplicit false
open Finset

abbrev P := Fin 24
def groupOf (i : P) := Fin.ofNat 12 (i.val / 2)
def hue (i : P) := digit 0x643ba798829554a23b711060 i.val
def partner (i : P) : P := Fin.ofNat 24 ((0xaaa6495af8222b65a6e3d243202e2 >>> (5*i.val)) &&& 31)
def plain (i j : P) := L (groupOf i) (groupOf j)
def shifted (i j : P) := if partner i = j then (3 : G) else plain i j

theorem invol : ∀ i, partner (partner i) = i := by decide +kernel
theorem paired : ∀ i, plain i (partner i) = hue i := by decide +kernel
theorem fixed : ∀ i, partner i = i ↔ hue i = 3 := by decide +kernel

theorem flip (i j : P) : shifted i j = shifted j i := by
  have inv : partner i = j ↔ partner j = i := by
    constructor
    · rintro rfl
      exact invol i
    · rintro rfl
      exact invol j
  simp only [shifted,inv,plain,swap (groupOf i) (groupOf j)]

def hit (c k : G) : ℕ := if k = c then 1 else 0

set_option maxHeartbeats 200000000 in
theorem base : ∀ i c, (∑ j : P, hit c (plain i j)) = 2 := by decide +kernel

set_option maxHeartbeats 200000000 in
theorem hub : ∀ c, (∑ j : P, hit c (hue j)) = 2 := by decide +kernel

theorem special (i : P) (c : G) :
    (∑ j : P, hit c (shifted i j)) + hit c (hue i) = 2 + hit c 3 := by
  have w (j : P) :
      hit c (shifted i j) + (if partner i = j then hit c (hue i) else 0) =
      hit c (plain i j) + (if partner i = j then hit c 3 else 0) := by
    by_cases h : partner i = j
    · subst j
      simp only [shifted,ite_true,paired,Nat.add_comm]
    · simp [shifted,h]
  have z := sum_congr (s₁:=univ) rfl (fun j _ => w j)
  simpa only [sum_add_distrib,base,sum_ite_eq,mem_univ,ite_true] using z

end K34

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# A symmetric Latin square of order 18

Each group of five bits stores one entry starting with the low bits.
The diagonal label 17 represents the exceptional colour.
-/
namespace K29
open Finset
set_option autoImplicit false

abbrev G := Fin 18
abbrev O := Fin 17
abbrev star : G := 17

def row : ℕ → ℕ
  | 0 => 0x103384ca2a5e2634905b811
  | 1 => 0xc2424e4530a383d6e68620
  | 2 => 0x1684b140394cf692031442e
  | 3 => 0x265153040ce4731e0889ab
  | 4 => 0x127229a53090c7ac3100dd0
  | 5 => 0x1aa01ca66212e18a217c164
  | 6 => 0xa972067099500444b611ed
  | 7 => 0x14b2984849c818806f7360c
  | 8 => 0xe5335095a8110c1cc23c62
  | 9 => 0x61641cd12e2022928398af
  | 10 => 0x8e801e16c56a3990219589
  | 11 => 0x2007b8838b44b4858641d45
  | 12 => 0x1cf58991185a941cc58008a
  | 13 => 0x100ae2c23dc810cad4a8e6
  | 14 => 0x1e41c5627020d320ea2b121
  | 15 => 0x4d88c2b7c1862b80452507
  | 16 => 0x1916920f038255a54732043
  | 17 => 0x22c13c0e81067515a90acc8
  | _ => 0

def raw (i j : ℕ) := (row i >>> (5*j)) &&& 31

def Q (i j : G) : G := Fin.ofNat 18 (raw i.val j.val)

theorem symmQ : ∀ i j, Q i j = Q j i := by decide +kernel

theorem selfQ : ∀ i, Q i i = star := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem permQ : ∀ i c, ∃ j, ∀ k, Q i k = c ↔ k = j := by decide +kernel

theorem raw_lt : ∀ i j : G, raw i.val j.val < 18 := by decide +kernel

theorem not_star (g : O) : g.castSucc ≠ star := by
  intro hx
  have ht : g.val = 17 := congrArg Fin.val hx
  omega

def hit (c k : G) : ℤ := if k = c then 1 else 0
def changeAt (c g : G) := hit c star - hit c (Q star g)

variable {s : ℕ}

theorem row_total (i c : G) :
    (∑ j : O, hit c (Q i j.castSucc)) + hit c (Q i star) = 1 := by
  have full : (∑ j : G, hit c (Q i j)) = 1 := by
    obtain ⟨j,hj⟩ := permQ i c
    simp [hit,hj]
  rw [Fin.sum_univ_castSucc (n:=17)] at full
  exact full

theorem weighted (i c : G) (d : ℕ) :
    (d:ℤ)*(∑ j : O, hit c (Q i j.castSucc)) + d*hit c (Q i star) = d := by
  rw [← mul_add,row_total,mul_one]

def Balanced {V : Type} [Fintype V] [DecidableEq V] (f : V → V → G) (d : ℕ) :=
  ∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d

theorem balance_of_total {V : Type} [Fintype V] [DecidableEq V] {f : V → V → G} {d : ℕ}
    (diag : ∀ x, f x x = star)
    (tally : ∀ x c, (∑ y, hit c (f x y)) = (d:ℤ)+hit c star) :
    Balanced f d := by
  intro x c
  have eq : ∀ y, hit c (f x y) =
      (if y ≠ x ∧ f x y = c then (1:ℤ) else 0) +
      (if y = x then hit c star else 0) := by
    intro y
    by_cases h : y = x
    · simp [h,diag]
    simp [h,hit]
  have sum := tally x c
  simp only [eq,sum_add_distrib] at sum
  rw [Fintype.sum_ite_eq',← natCast_card_filter] at sum
  omega

end K29

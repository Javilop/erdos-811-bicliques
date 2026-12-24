module

public import TwoNine
public import ThreeThree
public import TwoFive
public import FourFour

/-! The four negative results, in a single module for kernel replay. -/
public section

namespace Bicliques
open Finset
set_option autoImplicit false

theorem two_nine (n : ℕ) (large : 5797 ≤ n) :
    (∃ (d : ℕ) (f : Fin n → Fin n → Fin 18),
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ (x : Fin 2 → Fin n) (z : Fin 9 → Fin n),
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l))) ↔ n % 36 = 1 :=
  K29.admissible_orders n large

theorem three_three (d : ℕ) (residue : d % 16 = 7) :
    ∃ f : Fin (9*d+1) → Fin (9*d+1) → Fin 9,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ x z : Fin 3 → Fin (9*d+1),
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l)) :=
  K33.all_orders d residue

theorem two_five (d : ℕ) (residue : d % 18 = 8) :
    ∃ f : Fin (10*d+1) → Fin (10*d+1) → Fin 10,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ (x : Fin 2 → Fin (10*d+1)) (z : Fin 5 → Fin (10*d+1)),
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l)) :=
  K25.all_orders d residue

theorem four_four (d : ℕ) (residue : d % 30 = 14) :
    ∃ f : Fin (16*d+1) → Fin (16*d+1) → Fin 16,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ x z : Fin 4 → Fin (16*d+1),
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l)) :=
  K44.all_orders d residue

end Bicliques

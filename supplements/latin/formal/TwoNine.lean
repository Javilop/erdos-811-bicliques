module

public import Projection

/-! No assumption about the existence of a factorization or about a lift is needed. -/
public section
namespace K29
open Finset
set_option autoImplicit false

theorem collision {d s : ℕ} (P : Plan d s)
    (x : Fin 2 → Fin (18*d+1)) (z : Fin 9 → Fin (18*d+1)) :
    ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ painted P (x i) (z j) = painted P (x k) (z l) := by
  by_contra fail
  apply no_rainbow P ((number P).symm ∘ x) ((number P).symm ∘ z)
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  by_cases a : i = k
  · by_cases b : j = l
    · exact Prod.ext a b
    exact False.elim (fail ⟨i,j,k,l,Or.inr b,h⟩)
  exact False.elim (fail ⟨i,j,k,l,Or.inl a,h⟩)

theorem every_even_degree (d : ℕ) (large : 322 ≤ d) (parity : Even d) :
    ∃ f : Fin (18*d+1) → Fin (18*d+1) → Fin 18,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ (x : Fin 2 → Fin (18*d+1)) (z : Fin 9 → Fin (18*d+1)),
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l)) := by
  obtain ⟨P⟩ := plan_large large parity
  exact ⟨painted P,fun _ _ => symmetric P _ _,numbered_balance P,collision P⟩

/-- The non-rainbow conclusion applies even to arbitrary arrays of vertices.
Taking two disjoint lists with no repetitions gives the graph-theoretic claim. -/
theorem admissible_orders (n : ℕ) (large : 5797 ≤ n) :
    (∃ (d : ℕ) (f : Fin n → Fin n → Fin 18),
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ (x : Fin 2 → Fin n) (z : Fin 9 → Fin n),
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l))) ↔ n % 36 = 1 := by
  constructor
  · rintro ⟨d,f,sym,deg,_⟩
    have size := size_necessary (by omega) f deg
    obtain ⟨k,hk⟩ := parity_necessary (by omega) (by decide) ⟨9,rfl⟩ f sym deg
    omega
  intro valid
  let d := 2*(n/36)
  have size : n = 18*d+1 := by unfold d;omega
  have hd : 322 ≤ d := by omega
  have even : Even d := ⟨n/36,by unfold d;omega⟩
  have exist := every_even_degree d hd even
  rw [← size] at exist
  exact ⟨d,exist⟩

end K29

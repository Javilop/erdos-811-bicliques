module

public import Latin

@[expose] public section

/-! A three by three array of binary sums cannot cover the eight labels. -/
namespace K33
open Finset
set_option autoImplicit false

abbrev G := Fin 8
abbrev Side := Fin 3
abbrev Slot := Side × Side

def plus (x y : G) : G := Fin.ofNat 8 (x.val ^^^ y.val)

theorem swap : ∀ x y, plus x y = plus y x := by decide +kernel

theorem solve : ∀ x c, ∃ y, ∀ u, plus x u = c ↔ u = y := by decide +kernel

def square : Latin.Square 8 := ⟨plus,swap,solve⟩

/- Each nonzero binary functional is represented by its table. -/
def linear (u : Fin 7) (x : G) : Fin 2 :=
  let v := u.val + 1
  Fin.ofNat 2 (((x.val &&& v) &&& 1) + (((x.val &&& v) >>> 1) &&& 1) + ((x.val &&& v) >>> 2))

theorem four : ∀ u : Fin 7, ∀ b : Fin 2, #(univ.filter fun x => linear u x = b) = 4 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem planes : ∀ a b c : G, ∃ u : Fin 7, ∀ y : G,
    linear u (plus a y) = linear u (plus b y) ∧ linear u (plus a y) = linear u (plus c y) := by
  decide +kernel

theorem obstruction (x z : Side → G)
    (all : ∀ c : G, ∃ p : Slot, plus (x p.1) (z p.2) = c) : False := by
  obtain ⟨u,hu⟩ := planes (x 0) (x 1) (x 2)
  let f (j : Side) := linear u (plus (x 0) (z j))
  have eq (i j : Side) : linear u (plus (x i) (z j)) = f j := by
    rcases (show ∀ i : Side, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with h|h|h
    · rw [h]
    · rw [h];exact (hu _).1.symm
    rw [h];exact (hu _).2.symm
  let S (b : Fin 2) := univ.filter fun j => f j = b
  have need (b : Fin 2) : 2 ≤ #(S b) := by
    let label (p : Slot) := plus (x p.1) (z p.2)
    have sub : (univ.filter fun i => linear u i = b) ⊆ (univ ×ˢ S b).image label := by
      intro c hc
      obtain ⟨p,hp⟩ := all c
      refine mem_image.mpr ⟨p,mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,hp⟩
      rw [← eq p.1,hp]
      exact (mem_filter.mp hc).2
    have le := (card_le_card sub).trans card_image_le
    rw [four,card_product,card_univ,Fintype.card_fin] at le
    omega
  have sum : #(S 0) + #(S 1) = 3 := by
    have h := sum_card_fiberwise_eq_card_filter univ univ f
    simpa [S,Side,Fin.sum_univ_succ] using h
  have := need 0
  have := need 1
  omega

theorem all_orders (d : ℕ) (residue : d % 16 = 7) :
    ∃ f : Fin (9*d+1) → Fin (9*d+1) → Fin 9,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ x z : Fin 3 → Fin (9*d+1),
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l)) := by
  have fit : Latin.Square.Fits 8 d (d/16) := by unfold Latin.Square.Fits;omega
  exact square.excluded (a:=3) (b:=3) rfl obstruction fit

theorem unbounded (N : ℕ) :
    ∃ (n d : ℕ) (f : Fin n → Fin n → Fin 9),
      n > N ∧ 0 < d ∧ n = 9*d+1 ∧
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ x z : Fin 3 → Fin n,
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l)) := by
  obtain ⟨f,h⟩ := all_orders (16*N+7) (by omega)
  exact ⟨_,_,f,by omega,by omega,rfl,h⟩

end K33

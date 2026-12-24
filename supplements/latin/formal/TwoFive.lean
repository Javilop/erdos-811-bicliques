module

public import Latin

@[expose] public section

/-! No five columns of a two-row array of ternary sums cover all nine labels. -/
namespace K25
open Finset
set_option autoImplicit false

abbrev G := Fin 9
abbrev Slot := Fin 2 × Fin 5

def plus (x y : G) : G :=
  Fin.ofNat 9 (3*((x.val/3+y.val/3)%3)+(x.val+y.val)%3)

theorem swap : ∀ x y, plus x y = plus y x := by decide +kernel

theorem solve : ∀ x c, ∃ y, ∀ u, plus x u = c ↔ u = y := by decide +kernel

def square : Latin.Square 9 := ⟨plus,swap,solve⟩

/-- Representatives of the four directions of linear functionals on the plane. -/
def linear (u : Fin 4) (x : G) : Fin 3 :=
  if u.val = 3 then Fin.ofNat 3 (x.val/3)
  else Fin.ofNat 3 (x.val+u.val*(x.val/3))

theorem three : ∀ u : Fin 4, ∀ b : Fin 3, #(univ.filter fun x => linear u x = b) = 3 := by
  decide +kernel

theorem lines : ∀ a b : G, ∃ u : Fin 4, ∀ y : G,
    linear u (plus a y) = linear u (plus b y) := by
  decide +kernel

theorem obstruction (x : Fin 2 → G) (z : Fin 5 → G)
    (all : ∀ c : G, ∃ p : Slot, plus (x p.1) (z p.2) = c) : False := by
  obtain ⟨u,hu⟩ := lines (x 0) (x 1)
  let f (j : Fin 5) := linear u (plus (x 0) (z j))
  have eq (i : Fin 2) (j : Fin 5) : linear u (plus (x i) (z j)) = f j := by
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with h|h
    · rw [h]
    rw [h];exact (hu _).symm
  let S (b : Fin 3) := univ.filter fun j => f j = b
  have need (b : Fin 3) : 2 ≤ #(S b) := by
    let label (p : Slot) := plus (x p.1) (z p.2)
    have sub : (univ.filter fun i => linear u i = b) ⊆ (univ ×ˢ S b).image label := by
      intro c hc
      obtain ⟨p,hp⟩ := all c
      refine mem_image.mpr ⟨p,mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,hp⟩
      rw [← eq p.1,hp]
      exact (mem_filter.mp hc).2
    have le := (card_le_card sub).trans card_image_le
    rw [three,card_product,card_univ,Fintype.card_fin] at le
    omega
  have sum : #(S 0) + #(S 1) + #(S 2) = 5 := by
    have h := sum_card_fiberwise_eq_card_filter univ univ f
    simpa [S,Fin.sum_univ_succ,add_assoc] using h
  have := need 0
  have := need 1
  have := need 2
  omega

theorem all_orders (d : ℕ) (residue : d % 18 = 8) :
    ∃ f : Fin (10*d+1) → Fin (10*d+1) → Fin 10,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ (x : Fin 2 → Fin (10*d+1)) (z : Fin 5 → Fin (10*d+1)),
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l)) := by
  have fit : Latin.Square.Fits 9 d (d/18) := by unfold Latin.Square.Fits;omega
  exact square.excluded (a:=2) (b:=5) rfl obstruction fit

theorem unbounded (N : ℕ) :
    ∃ (n d : ℕ) (f : Fin n → Fin n → Fin 10),
      n > N ∧ 0 < d ∧ n = 10*d+1 ∧
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ (x : Fin 2 → Fin n) (z : Fin 5 → Fin n),
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l)) := by
  obtain ⟨f,h⟩ := all_orders (18*N+8) (by omega)
  exact ⟨_,_,f,by omega,by omega,rfl,h⟩

end K25

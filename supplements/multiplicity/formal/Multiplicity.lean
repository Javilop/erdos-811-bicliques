module

public import Projection

/-! The quantitative obstruction, with ordinary vertices numbered from
zero. Both bounds concern labelled maps. -/
@[expose] public section
namespace K34
set_option autoImplicit false
open Finset

def cell {n : ℕ} (f : Fin n → Fin n → G) (z : Place → Fin n) (p : Cell) :=
  f (z (.inl p.1)) (z (.inr p.2))

def copies {n : ℕ} (f : Fin n → Fin n → G) : Finset (Place → Fin n) :=
  univ.filter (fun z =>
    (∀ i j, z i = z j → i = j) ∧ (∀ p q, cell f z p = cell f z q → p = q))

theorem below {n : ℕ} (f : Fin n → Fin n → G) : copies f ⊆ maps f := by
  intro z hz
  have inj : Function.Injective (cell f z) := fun _ _ h => (mem_filter.mp hz).2.2 _ _ h
  have card : Fintype.card Cell = Fintype.card G := by simp [Cell,R,C,G]
  have onto := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,card⟩).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro c
  obtain ⟨⟨i,j⟩,h⟩ := onto c
  exact ⟨i,j,h⟩

theorem all_orders (d : ℕ) (even : Even d) :
    ∃ f : Fin (12*d+1) → Fin (12*d+1) → Fin 12,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      #(maps f) ≤ 19*(12*d+1)^6 ∧
      #(copies f) ≤ 19*(12*d+1)^6 := by
  obtain ⟨t,ht⟩ := even
  have hd : d = 2*t := by omega
  let e : Fin (12*d+1) ≃ V t :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,size,hd])
  have bound : #(maps (onLabels e)) ≤ 19*(12*d+1)^6 := by
    simpa only [Fintype.card_fin] using few e
  exact ⟨onLabels e,fun _ _ => symmetry _ _,fun x c => (degree e x c).trans hd.symm,
    bound,(card_le_card (below _)).trans bound⟩

end K34

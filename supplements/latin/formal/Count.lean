module

public import Parts

@[expose] public section

/-! A pair of rows can never cover all ordinary labels in nine columns. -/
namespace K29
open Finset
set_option autoImplicit false

abbrev R := Fin 2
abbrev C := Fin 9
abbrev Slot := R × C

def cols (X : R → G) (Z : C → G) (a : Class) :=
  univ.filter fun j => part (X 0) (X 1) (Q (X 0) (Z j)) = a

theorem subtotal {α : Type} [Fintype α] (c : α → Class) :
    #(univ.filter fun i => c i = 0) + #(univ.filter fun i => c i = 1) +
      #(univ.filter fun i => c i = 2) = Fintype.card α := by
  have t := sum_card_fiberwise_eq_card_filter univ univ c
  simpa [Class,Fin.sum_univ_succ,add_assoc] using t

theorem not_cover (X : R → G) (Z : C → G) (hx : X 0 ≠ X 1)
    (cover : ∀ c : O, ∃ e : Slot, Q (X e.1) (Z e.2) = c.castSucc) : False := by
  choose p hp using cover
  have inj : Function.Injective p := by
    intro i j h
    have eq := hp i
    rw [h,hp] at eq
    exact (Fin.castSucc_injective _ eq).symm
  have bound (a : Class) :
      #(labels (X 0) (X 1) a) + 1 ≤ 2 * #(cols X Z a) := by
    have sub : (labels (X 0) (X 1) a).image p ⊆ univ ×ˢ cols X Z a := by
      intro e he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      have ha := (mem_filter.mp hi).2
      rw [← hp] at ha
      rcases (show ∀ x : R, x = 0 ∨ x = 1 by decide) (p i).1 with h|h
      · rw [h] at ha
        exact ha
      rw [h] at ha
      rw [same_part]
      exact ha
    have card := card_le_card sub
    rw [card_image_of_injective _ inj,card_product,card_univ,Fintype.card_fin] at card
    have odd := odd_labels (X 0) (X 1) hx a
    omega
  have all₁ : #(labels (X 0) (X 1) 0) + #(labels (X 0) (X 1) 1) +
      #(labels (X 0) (X 1) 2) = 17 :=
    (subtotal (fun i : O => part (X 0) (X 1) i.castSucc)).trans (Fintype.card_fin _)
  have all₂ : #(cols X Z 0) + #(cols X Z 1) + #(cols X Z 2) = 9 :=
    (subtotal (fun j => part (X 0) (X 1) (Q (X 0) (Z j)))).trans (Fintype.card_fin _)
  have c₀ := bound 0
  have c₁ := bound 1
  have c₂ := bound 2
  omega

end K29

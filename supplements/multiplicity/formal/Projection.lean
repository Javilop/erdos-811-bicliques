module

public import Events

/-! The projection statement applies to all maps, even before imposing
injectivity on the seven vertices of the rainbow copy. -/
@[expose] public section
namespace K34
set_option autoImplicit false
open Finset
variable {t : ℕ}

def root : V t → G
  | none => 0
  | some p => groupOf p.2

def mate : V t → V t
  | none => none
  | some p => some (p.1, partner p.2)

theorem clean (x y : V t) (hx : x ≠ none) (hy : y ≠ none) (hn : y ≠ mate x) :
    colour x y = L (root x) (root y) := by
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp hx
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp hy
  subst x
  subst y
  by_cases h : p.1 = q.1
  · have off : partner p.2 ≠ q.2 := by
      intro r
      exact hn (congrArg some (Prod.ext h.symm r.symm))
    simp [colour,h,shifted,off,root,plain]
  simp [colour,h,root,plain]

variable {α : Type} [Fintype α] [DecidableEq α]

def maps (c : α → α → G) : Finset (Place → α) :=
  univ.filter (fun z => ∀ h : G, ∃ i : R, ∃ j : C, c (z (.inl i)) (z (.inr j)) = h)

def onLabels (e : α ≃ V t) (x y : α) : G := colour (e x) (e y)

theorem covered (e : α ≃ V t) :
    maps (onLabels e) ⊆ univ.biUnion (event (e.symm none) (e.symm ∘ mate ∘ e)) := by
  intro z hz
  have full := (mem_filter.mp hz).2
  by_contra miss
  have bad (a : Reason) :
      z (coord a) ≠ forced (e.symm none) (e.symm ∘ mate ∘ e) z a := by
    intro eq
    exact miss (mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,eq⟩⟩)
  have ordinary (i : Place) : e (z i) ≠ none := by
    intro eq
    exact bad (.inl i) (e.eq_symm_apply.mpr eq)
  have free (i : R) (j : C) : e (z (.inr j)) ≠ mate (e (z (.inl i))) := by
    intro eq
    exact bad (.inr (i,j)) (e.eq_symm_apply.mpr eq)
  apply obstruct (fun i => root (e (z (.inl i)))) (fun j => root (e (z (.inr j))))
  intro c
  obtain ⟨i,j,hij⟩ := full c
  exact ⟨i,j,(clean _ _ (ordinary _) (ordinary _) (free i j)).symm.trans hij⟩

theorem few (e : α ≃ V t) : #(maps (onLabels e)) ≤ 19*Fintype.card α ^ 6 :=
  (card_le_card (covered e)).trans (union_bound _ _)

theorem degree (e : α ≃ V t) (x : α) (c : G) :
    #(univ.filter fun y => y ≠ x ∧ onLabels e x y = c) = 2*t := by
  rw [← balance (e x) c,card_filter,card_filter]
  apply Fintype.sum_equiv e
  intro y
  by_cases h : y = x
  · simp [h]
  by_cases h' : colour (e x) (e y) = c <;> simp [onLabels,h,h']

end K34

module

public import Lift
public import Count

@[expose] public section

/-! Any rainbow array would still cover every ordinary label in the quotient. -/

namespace K29
open Finset
set_option autoImplicit false

variable {s d : ℕ} {P : Plan d s}

theorem distinct_group (x y : Vertex P) (h : project x = project y)
    (ord : colour P x y ≠ star) : project x = star := by
  cases x with
  | inl x =>
    have e := narrow _ _ ord
    rw [← h] at e
    exact False.elim (ord (e.trans (selfQ _)))
  | inr _ => rfl

theorem external_star (x y : Vertex P) (hx : project x ≠ star) (hy : project y ≠ star)
    (h : colour P x y = star) : project x = project y := by
  cases x with
  | inr x => exact False.elim (hx rfl)
  | inl x =>
    cases y with
    | inr y => exact False.elim (hy rfl)
    | inl y =>
      obtain ⟨z,hz⟩ := permQ x.1.castSucc star
      exact ((hz _).mp (selfQ _)).trans ((hz _).mp h).symm

theorem extends_at (x y z : Vertex P) (h : project x = project y)
    (ord : colour P x y ≠ star) (diff : project z ≠ project y)
    (special : colour P x z = star) :
    colour P x y = Q (project x) (project z) := by
  have hx := distinct_group _ _ h ord
  have hz : project z ≠ star := by rwa [← hx,h]
  rw [narrow _ _ ord,← h,hx]
  cases x with
  | inl x => exact False.elim (not_star x.1 hx)
  | inr x =>
    cases z with
    | inr _ => exact False.elim (hz rfl)
    | inl z =>
      have e : gate z = x := by
        by_contra ne
        have sp : Q z.1.castSucc star = star := by
          simpa [colour,bridge,ne] using special
        obtain ⟨v,hv⟩ := permQ z.1.castSucc star
        exact not_star _ (((hv _).mp (selfQ _)).trans ((hv _).mp sp).symm)
      rw [← e]
      simp [ordinary,tag,project,gate]

def paint (P : Plan d s) (x : R → Vertex P) (z : C → Vertex P) (e : Slot) :=
  colour P (x e.1) (z e.2)

variable {x : R → Vertex P} {z : C → Vertex P}

theorem covers (inj : Function.Injective (paint P x z)) :
    Function.Surjective (paint P x z) := by
  have num : #(univ.image (paint P x z)) = Fintype.card G := by
    rw [card_image_of_injective _ inj, card_univ]
    simp [Slot,R,C,G]
  intro a
  obtain ⟨e,_,h⟩ := mem_image.mp (show a ∈ univ.image (paint P x z) by
    rw [eq_univ_of_card _ num]
    exact mem_univ _)
  exact ⟨e,h⟩

theorem projected (inj : Function.Injective (paint P x z)) :
    Function.Injective (project ∘ x) ∧ Function.Injective (project ∘ z) := by
  obtain ⟨⟨a,b⟩,special⟩ := covers inj star
  have off (i : R) (j : C) (h : i ≠ a ∨ j ≠ b) : colour P (x i) (z j) ≠ star := by
    intro eq
    have same := inj (show paint P x z (i,j) = _ from eq.trans special.symm)
    exact h.elim (fun ne => ne (congrArg Prod.fst same)) (fun ne => ne (congrArg Prod.snd same))
  constructor
  · intro l r e
    change project (x l) = project (x r) at e
    obtain ⟨j,hj⟩ := (show ∀ b : C, ∃ j : C, j ≠ b by decide) b
    have he : paint P x z (l,j) = paint P x z (r,j) := by
      have ol := off l j (Or.inr hj)
      have ort := off r j (Or.inr hj)
      change colour P (x l) (z j) = colour P (x r) (z j)
      rw [symmetric P] at ol ort
      rw [symmetric P (x l),symmetric P (x r)]
      rw [narrow _ _ ol,narrow _ _ ort,e]
    exact congrArg Prod.fst (inj he)
  intro l r e
  change project (z l) = project (z r) at e
  obtain ⟨i,hi⟩ := (show ∀ a : R, ∃ i : R, i ≠ a by decide) a
  have he : paint P x z (i,l) = paint P x z (i,r) := by
    change colour P (x i) (z l) = colour P (x i) (z r)
    rw [narrow _ _ (off i l (Or.inl hi)),narrow _ _ (off i r (Or.inl hi)),e]
  exact congrArg Prod.snd (inj he)

theorem projected_cover (inj : Function.Injective (paint P x z)) (c : O) :
    ∃ e : Slot, Q (project (x e.1)) (project (z e.2)) = c.castSucc := by
  obtain ⟨⟨i,j⟩,eq⟩ := covers inj c.castSucc
  change colour P (x i) (z j) = c.castSucc at eq
  have ord : colour P (x i) (z j) ≠ star := eq ▸ not_star c
  by_cases same : project (x i) = project (z j)
  case neg => exact ⟨(i,j),(original _ _ same ord).symm.trans eq⟩
  have hx := distinct_group _ _ same ord
  have hz := same.symm.trans hx
  obtain ⟨ix,iz⟩ := projected inj
  obtain ⟨⟨a,b⟩,special⟩ := covers inj star
  change colour P (x a) (z b) = star at special
  by_cases ai : a = i
  · subst a
    have ne : project (z b) ≠ project (z j) := by
      intro h
      rw [show b = j from iz h] at special
      exact ord special
    exact ⟨(i,b),(extends_at _ _ _ same ord ne special).symm.trans eq⟩
  have ha : project (x a) ≠ project (x i) := fun h => ai (ix h)
  by_cases bj : b = j
  · subst b
    rw [symmetric P] at special
    rw [symmetric P] at ord eq
    refine ⟨(a,j),?_⟩
    change Q (project (x a)) (project (z j)) = _
    rw [symmQ]
    exact (extends_at _ _ _ same.symm ord ha special).symm.trans eq
  have hb : project (z b) ≠ project (z j) := fun h => bj (iz h)
  rw [hx] at ha
  rw [hz] at hb
  have pair := external_star _ _ ha hb special
  have p : colour P (x a) (z j) ≠ star := by
    intro h
    have e := inj (show paint P x z (a,b) = paint P x z (a,j) from special.trans h.symm)
    exact bj (congrArg Prod.snd e)
  have q : colour P (x i) (z b) ≠ star := by
    intro h
    have e := inj (show paint P x z (a,b) = paint P x z (i,b) from special.trans h.symm)
    exact ai (congrArg Prod.fst e)
  have duplicate : paint P x z (a,j) = paint P x z (i,b) := by
    change colour P (x a) (z j) = colour P (x i) (z b)
    rw [original _ _ (by rwa [hz]) p,original _ _ (by rw [hx];exact Ne.symm hb) q,
      hx,hz,pair,symmQ]
  exact False.elim (ai (congrArg Prod.fst (inj duplicate)))

theorem no_rainbow (P : Plan d s) (x : R → Vertex P) (z : C → Vertex P) :
    ¬ Function.Injective (paint P x z) := by
  intro inj
  exact not_cover (project ∘ x) (project ∘ z)
    (fun h => (by decide : (0 : R) ≠ 1) ((projected inj).1 h)) (projected_cover inj)

end K29

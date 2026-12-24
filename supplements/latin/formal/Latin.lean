module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
A lift of a symmetric Latin square with one additional colour.
The difference interval [t+1,d+t] is invariant under negation
modulo d+2t+1, and its d entries are all nonzero.
-/

namespace Latin
open Finset
set_option autoImplicit false

abbrev length (d t : ℕ) := d+2*t+1
abbrev Pos (d t : ℕ) := Fin (length d t)
abbrev Vertex (r d t : ℕ) := Fin r × Pos d t

variable {r d t : ℕ}

structure Square (r : ℕ) where
  entry : Fin r → Fin r → Fin r
  sym : ∀ i j, entry i j = entry j i
  row : ∀ i c, ∃ j, ∀ k, entry i k = c ↔ k = j

def shift (i : Pos d t) (k : Fin d) : Pos d t :=
  ⟨if i.val+t+1+k.val < length d t then i.val+t+1+k.val else i.val+t+1+k.val-length d t,
    by have hi : i.val < d+2*t+1 := i.isLt; unfold length;split <;> omega⟩

def dest (i : Pos d t) := univ.image (shift i)

theorem shift_injective (i : Pos d t) : Function.Injective (shift i) := by
  intro j k eq
  have h := congrArg Fin.val eq
  simp only [shift,length] at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem dest_card (i : Pos d t) : #(dest i) = d := by
  rw [dest,card_image_of_injective _ (shift_injective i),card_univ,Fintype.card_fin]

theorem no_self (i : Pos d t) : i ∉ dest i := by
  intro mem
  obtain ⟨k,_,eq⟩ := mem_image.mp mem
  have h := congrArg Fin.val eq
  simp only [shift,length] at h
  split at h <;> omega

theorem reverse {i j : Pos d t} (h : j ∈ dest i) : i ∈ dest j := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp h
  have hi : i.val < d+2*t+1 := i.isLt
  refine mem_image.mpr ⟨⟨d-1-k.val,by omega⟩,mem_univ _,?_⟩
  apply Fin.ext
  simp only [shift,length]
  split_ifs <;> omega

namespace Square
variable (L : Square r)

def colour (p q : Vertex r d t) : Fin (r+1) :=
  if q.2 ∈ dest p.2 then (L.entry p.1 q.1).castSucc else Fin.last r

theorem symmetric (p q : Vertex r d t) : L.colour p q = L.colour q p := by
  have eq : q.2 ∈ dest p.2 ↔ p.2 ∈ dest q.2 := ⟨reverse,reverse⟩
  simp only [colour,eq,L.sym p.1 q.1]

def neighbours (p : Vertex r d t) (c : Fin (r+1)) :=
  univ.filter fun q => q ≠ p ∧ L.colour p q = c

theorem degree_ordinary (p : Vertex r d t) (c : Fin r) : #(L.neighbours p c.castSucc) = d := by
  obtain ⟨y,hy⟩ := L.row p.1 c
  have eq : L.neighbours p c.castSucc = {y} ×ˢ dest p.2 := by
    ext q
    simp only [neighbours,mem_filter,mem_univ,true_and,mem_product,mem_singleton]
    constructor
    · rintro ⟨_,h⟩
      by_cases good : q.2 ∈ dest p.2
      · rw [colour,ite_eq_left good] at h
        exact ⟨(hy q.1).mp (Fin.castSucc_injective _ h),good⟩
      rw [colour,ite_eq_right good] at h
      exact False.elim (Fin.castSucc_ne_last _ h.symm)
    rintro ⟨qy,good⟩
    refine ⟨fun h => no_self p.2 (h ▸ good),?_⟩
    rw [colour,ite_eq_left good,(hy q.1).mpr qy]
  rw [eq,card_product,card_singleton,one_mul,dest_card]

def Fits (r d t : ℕ) := r*(2*t+1) = d+1

theorem size_vertex (fit : Fits r d t) :
    Fintype.card (Vertex r d t) = (r+1)*d+1 := by
  simp only [Vertex,Pos,Fintype.card_prod,Fintype.card_fin,length]
  unfold Fits at fit
  rw [add_assoc,mul_add,fit]
  ring

theorem degree_last (fit : Fits r d t) (p : Vertex r d t) :
    #(L.neighbours p (Fin.last r)) = d := by
  let S := univ.filter (fun q => q ≠ p)
  have size' : #S + 1 = (r+1)*d+1 := by
    have := card_filter_add_card_filter_not (s:=univ) (fun q => q = p)
    have eq : univ.filter (fun q => q = p) = {p} := by ext q;simp
    rw [eq,card_singleton,card_univ,size_vertex fit] at this
    rw [add_comm]
    exact this
  have h := sum_card_fiberwise_eq_card_filter S univ (L.colour p)
  have total : (∑ c : Fin (r+1), #(L.neighbours p c)) = #S := by
    simpa [S,neighbours,filter_filter] using h
  rw [Fin.sum_univ_castSucc (n:=r)] at total
  simp only [degree_ordinary,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at total
  rw [add_mul,one_mul] at size'
  omega

theorem balanced (fit : Fits r d t) (p : Vertex r d t) (c : Fin (r+1)) :
    #(univ.filter fun q => q ≠ p ∧ L.colour p q = c) = d := by
  exact Fin.lastCases (motive:= fun k : Fin (r+1) => #(L.neighbours p k) = d)
    (L.degree_last fit p) (L.degree_ordinary p) c

noncomputable def number (fit : Fits r d t) : Vertex r d t ≃ Fin ((r+1)*d+1) :=
  Fintype.equivFinOfCardEq (size_vertex fit)

noncomputable def painted (fit : Fits r d t) (p q : Fin ((r+1)*d+1)) : Fin (r+1) :=
  L.colour ((number fit).symm p) ((number fit).symm q)

theorem numbered_balance (fit : Fits r d t) (p : Fin ((r+1)*d+1)) (c : Fin (r+1)) :
    #(univ.filter fun q => q ≠ p ∧ L.painted fit p q = c) = d := by
  refine Eq.trans ?_ (L.balanced fit ((number fit).symm p) c)
  rw [card_filter,card_filter]
  refine Fintype.sum_equiv (number fit).symm _ _ ?_
  intro q
  apply ite_congr
  · simp [painted]
  · exact fun _ => rfl
  exact fun _ => rfl

theorem ordinary {p q : Vertex r d t} {c : Fin r} (h : L.colour p q = c.castSucc) :
    L.entry p.1 q.1 = c := by
  unfold colour at h
  split at h
  · exact Fin.castSucc_injective _ h
  exact False.elim (Fin.castSucc_ne_last _ h.symm)

/-- The vertex and edge types describe any finite pattern with r+1 edges.
The endpoint functions need not satisfy simplicity assumptions. -/
theorem projection {V E : Type} [Fintype E] (fit : Fits r d t)
    (edges : Fintype.card E = r + 1) (a b : E → V)
    (f : V → Fin ((r+1)*d+1))
    (inj : Function.Injective fun e => L.painted fit (f (a e)) (f (b e))) :
    ∃ g : V → Fin r, ∀ c : Fin r, ∃ e, L.entry (g (a e)) (g (b e)) = c := by
  let paint (e : E) := L.painted fit (f (a e)) (f (b e))
  have card : #(univ.image paint) = Fintype.card (Fin (r+1)) := by
    rw [card_image_of_injective _ inj, card_univ, edges, Fintype.card_fin]
  refine ⟨fun v => ((number fit).symm (f v)).1,?_⟩
  intro c
  obtain ⟨e,_,h⟩ := mem_image.mp (show c.castSucc ∈ univ.image paint by
    rw [eq_univ_of_card _ card]
    exact mem_univ _)
  exact ⟨e,L.ordinary h⟩

theorem excluded {a b : ℕ} (size : a*b = r+1)
    (fail : ∀ (x : Fin a → Fin r) (z : Fin b → Fin r),
      (∀ c : Fin r, ∃ p : Fin a × Fin b, L.entry (x p.1) (z p.2) = c) → False)
    (fit : Fits r d t) :
    ∃ f : Fin ((r+1)*d+1) → Fin ((r+1)*d+1) → Fin (r+1),
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ (x : Fin a → Fin ((r+1)*d+1)) (z : Fin b → Fin ((r+1)*d+1)),
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l)) := by
  refine ⟨L.painted fit,fun _ _ => L.symmetric _ _,L.numbered_balance fit,?_⟩
  intro x z
  let u := fun p : Fin a × Fin b => Sum.inl (β := Fin b) p.1
  let v := fun p : Fin a × Fin b => Sum.inr (α := Fin a) p.2
  have count : Fintype.card (Fin a × Fin b) = r+1 := by simpa using size
  by_contra no
  have inj : Function.Injective (fun p : Fin a × Fin b => L.painted fit (x p.1) (z p.2)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    by_cases hi : i = k
    · by_cases hj : j = l
      · exact Prod.ext hi hj
      exact False.elim (no ⟨i,j,k,l,Or.inr hj,h⟩)
    exact False.elim (no ⟨i,j,k,l,Or.inl hi,h⟩)
  obtain ⟨g,hg⟩ := L.projection fit count u v (Sum.elim x z) inj
  exact fail (fun i => g (.inl i)) (fun j => g (.inr j)) hg

end Square
end Latin

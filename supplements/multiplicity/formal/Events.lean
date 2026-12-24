module

public import Balance
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Obstruction

/-! A union bound for arbitrary arrays of vertices. The input of a
constraint is a map on seven positions. One coordinate is completely
determined by the other six on the set satisfying that constraint. -/
@[expose] public section
namespace K34
set_option autoImplicit false
open Finset

abbrev Place := R ⊕ C
abbrev Reason := Place ⊕ Cell
variable {α : Type} [Fintype α] [DecidableEq α]

def coord : Reason → Place
  | .inl p => p
  | .inr q => .inr q.2

def forced (w : α) (m : α → α) (z : Place → α) : Reason → α
  | .inl _ => w
  | .inr q => m (z (.inl q.1))

def event (w : α) (m : α → α) (a : Reason) :=
  univ.filter (fun z : Place → α => z (coord a) = forced w m z a)

omit [Fintype α] [DecidableEq α] in
theorem agree (w : α) (m : α → α) (a : Reason) (x y : Place → α)
    (h : ∀ i, i ≠ coord a → x i = y i) : forced w m x a = forced w m y a := by
  cases a with
  | inl i => rfl
  | inr q => exact congrArg m (h (.inl q.1) (by simp [coord]))

theorem outside (p : Place) : Fintype.card {i // i ≠ p} = 6 := by
  rw [Fintype.card_subtype_compl (fun i => i = p)]
  simp [Place,R,C]

theorem event_size (w : α) (m : α → α) (a : Reason) :
    #(event w m a) ≤ Fintype.card α ^ 6 := by
  let restrict : ↥(event w m a) → ({i // i ≠ coord a} → α) := fun z i => z.val i.val
  have inj : Function.Injective restrict := by
    intro x y he
    have same (i : Place) (hi : i ≠ coord a) : x.val i = y.val i :=
      congrFun he ⟨i,hi⟩
    apply Subtype.ext
    funext j
    by_cases hj : j = coord a
    · rw [hj,(mem_filter.mp x.property).2,(mem_filter.mp y.property).2]
      exact agree w m a x.val y.val same
    exact same j hj
  simpa only [Fintype.card_coe,Fintype.card_fun,outside] using
    Fintype.card_le_of_injective restrict inj

theorem union_bound (w : α) (m : α → α) :
    #(univ.biUnion (event w m)) ≤ 19*Fintype.card α ^ 6 := by
  have num : #(univ : Finset Reason) = 19 := by
    simp [Reason,Cell,Place,R,C]
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ : Reason, Fintype.card α ^ 6 := sum_le_sum (fun a _ => event_size w m a)
    _ = _ := by rw [sum_const,num,smul_eq_mul]

end K34

module

public import Halves

/-! A graph on 24 t + 1 vertices, with degree 2 t in each colour. -/
@[expose] public section
namespace K34
set_option autoImplicit false
open Finset
abbrev V (t : ℕ) := Option (Fin t × P)
variable {t : ℕ}

def colour : V t → V t → G
  | none, none => 3
  | none, some p => hue p.2
  | some p, none => hue p.2
  | some p, some q =>
    if p.1 = q.1 then shifted p.2 q.2 else plain p.2 q.2

theorem symmetry (x y : V t) : colour x y = colour y x := by
  cases x with
  | none => cases y <;> rfl
  | some p =>
    cases y with
    | none => rfl
    | some q =>
      simp only [colour,flip p.2 q.2,eq_comm (a:=p.1),plain,swap (groupOf p.2) (groupOf q.2)]

theorem loop (x : V t) : colour x x = 3 := by
  cases x with
  | none => rfl
  | some p => simp [colour,shifted,plain,diag]

theorem total (x : V t) (c : G) : (∑ y : V t, hit c (colour x y)) = 2*t+hit c 3 := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  cases x with
  | none =>
    simp only [colour,hub,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  | some p =>
    have line (i : Fin t) :
        (∑ j : P, hit c (colour (some p) (some (i,j)))) +
          (if p.1 = i then hit c (hue p.2) else 0) =
        2 + (if p.1 = i then hit c 3 else 0) := by
      by_cases h : p.1 = i
      · simpa only [colour,h,ite_true] using special p.2 c
      · simp [colour,h,base]
    have z := sum_congr (s₁:=univ) rfl (fun i _ => line i)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      sum_ite_eq,mem_univ,ite_true] at z
    rw [add_comm]
    change _ + hit c (hue p.2) = _
    rw [z,mul_comm]

theorem balance (x : V t) (c : G) :
    #(univ.filter fun y => y ≠ x ∧ colour x y = c) = 2*t := by
  have line (y : V t) :
      (if y ≠ x ∧ colour x y = c then 1 else 0) + (if y = x then hit c 3 else 0)
      = hit c (colour x y) := by
    by_cases h : y = x
    · simp [h,loop]
    · simp [h,hit]
  have z := sum_congr (s₁:=univ) rfl (fun i _ => line i)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,total] at z
  rw [card_filter]
  exact Nat.add_right_cancel z

theorem size (t : ℕ) : Fintype.card (V t) = 12*(2*t)+1 := by
  simp only [V,P,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  ring

end K34

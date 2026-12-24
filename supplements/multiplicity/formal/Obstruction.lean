module

public import Square

/-! No 3 by 4 choice covers all symbols. -/
@[expose] public section
namespace K34
set_option autoImplicit false

abbrev R := Fin 3
abbrev C := Fin 4
abbrev Cell := R × C

def bit (i j : G) := 1 <<< (L i j).val
def col (j : G) := bit 0 j ||| bit 1 j ||| bit 2 j
def cover (a b c d : G) := col a ||| col b ||| col c ||| col d

set_option maxHeartbeats 600000000 in
theorem limit : ∀ a b c d : G, cover a b c d < 4095 := by decide +kernel

theorem included {x y : G} (h : small x) :
    (col y).testBit (L x y).val = true := by
  rcases h with rfl|rfl|rfl <;>
    simp [col,bit,Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem within {x y a b c d : G} (h : small x) (q : y = a ∨ y = b ∨ y = c ∨ y = d) :
    (cover a b c d).testBit (L x y).val = true := by
  have v := included (y:=y) h
  rcases q with rfl|rfl|rfl|rfl <;> simp [cover,Nat.testBit_or,v]

def complete (X : R → G) (Y : C → G) := ∀ c, ∃ i j, L (X i) (Y j) = c

theorem move (t : Sym) {X : R → G} {Y : C → G} (h : complete X Y) :
    complete (f t ∘ X) (f t ∘ Y) := by
  intro c
  obtain ⟨u,hu⟩ := surj t c
  obtain ⟨i,j,hij⟩ := h u
  exact ⟨i,j,(relabel t (X i) (Y j)).trans ((congrArg (g t) hij).trans hu)⟩

theorem obstruct (X : R → G) (Y : C → G) : ¬ complete X Y := by
  intro h
  obtain ⟨a,ha⟩ := start (X 0)
  obtain ⟨b,hb,h₁,h₂⟩ := finish (f a (X 1)) (f a (X 2))
  let x := f b ∘ f a ∘ X
  let y := f b ∘ f a ∘ Y
  have ht : complete x y := move b (move a h)
  have short (i : R) : small (x i) := by
    have e : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ q : R, q = 0 ∨ q = 1 ∨ q = 2) i
    rcases e with rfl|rfl|rfl
    · exact Or.inl ((congrArg (f b) ha).trans hb)
    · exact h₁
    · exact h₂
  apply Nat.not_le_of_lt (limit (y 0) (y 1) (y 2) (y 3))
  change 2^12-1 ≤ _
  apply Nat.le_of_testBit
  intro i hi
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hi
  obtain ⟨p,q,hpq⟩ := ht ⟨i,hi⟩
  have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
    (by decide : ∀ r : C, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) q
  have hq : y q = y 0 ∨ y q = y 1 ∨ y q = y 2 ∨ y q = y 3 := by
    rcases cases with rfl|rfl|rfl|rfl <;> simp
  have hbit := within (short p) hq
  rw [hpq] at hbit
  exact hbit

end K34

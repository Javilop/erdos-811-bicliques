module

public import Latin

/-! Four by four arrays in a symmetric Latin square of order 15.
Use translations to reduce the last finite test to 28125 arrays. -/
@[expose] public section

namespace K44
open Finset
set_option autoImplicit false

abbrev G := Fin 15
abbrev A := Fin 3
abbrev B := Fin 5

def add (x y : G) : G :=
  let i := x.val / 5
  let j := y.val / 5
  let k := (6-i-j)%3
  let z := if i=j then 3*(x.val+y.val) else (if k=0 then 31 else 30)-x.val-y.val
  Fin.ofNat 15 (k*5+z%5)

theorem swap : ∀ x y, add x y = add y x := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem solve : ∀ x c, ∃ y, ∀ u, add x u = c ↔ u = y := by decide +kernel

def square : Latin.Square 15 := ⟨add,swap,solve⟩

def packed (i : A) (a : B) : G := Fin.ofNat 15 (5*i.val+a.val)

def bit (x y : G) := 1 <<< (add x y).val

def column (x y : G) := bit 0 y ||| bit 5 y ||| bit 10 y ||| bit x y

def mask (x : G) (a b c : B) (d : G) :=
  column x (packed 0 a) ||| column x (packed 1 b) ||| column x (packed 2 c) ||| column x d

set_option maxHeartbeats 1000000000 in
theorem checked : ∀ x : G, ∀ a b c : B, ∀ d : G, mask x a b c d < 32767 := by
  decide +kernel

abbrev Side := Fin 4
abbrev Slot := Side × Side

def proj (x : G) : A := Fin.ofNat 3 (x.val/5)

def residue (x : G) : B := Fin.ofNat 5 x.val

def op (i j : A) : A := Fin.ofNat 3 (6-i.val-j.val)

theorem projection : ∀ x y, proj (add x y) = op (proj x) (proj y) := by decide +kernel

theorem fiber : ∀ t : A, #(univ.filter fun x => proj x = t) = 5 := by decide +kernel

def contribution (t i e f g h : A) :=
  (if op i e = t then 1 else 0) +
  ((if op i f = t then 1 else 0) +
  ((if op i g = t then 1 else 0) + (if op i h = t then 1 else 0)))

set_option maxHeartbeats 100000000 in
theorem shape : ∀ a b c d e f g h : A,
    (∀ t, 5 ≤ contribution t a e f g h + (contribution t b e f g h +
      (contribution t c e f g h + contribution t d e f g h))) →
    ∀ u, u = a ∨ u = b ∨ u = c ∨ u = d := by decide +kernel

theorem represented (x z : Side → G)
    (all : ∀ c : G, ∃ p : Slot, add (x p.1) (z p.2) = c) (u : A) :
    ∃ i, proj (x i) = u := by
  let label (p : Slot) := add (x p.1) (z p.2)
  have size (t : A) : 5 ≤ #(univ.filter fun p : Slot => proj (label p) = t) := by
    have sub : (univ.filter fun c => proj c = t) ⊆
        (univ.filter fun p => proj (label p) = t).image label := by
      intro c hc
      obtain ⟨p,hp⟩ := all c
      change label p = c at hp
      refine mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,?_⟩,hp⟩
      rw [hp]
      exact (mem_filter.mp hc).2
    rw [← fiber t]
    exact (card_le_card sub).trans card_image_le
  have h := shape (proj (x 0)) (proj (x 1)) (proj (x 2)) (proj (x 3))
    (proj (z 0)) (proj (z 1)) (proj (z 2)) (proj (z 3)) (by
      intro t
      simpa only [card_filter,Fintype.sum_prod_type,Slot,Side,Fin.sum_univ_succ,
        Finset.univ_eq_empty,Finset.sum_empty,add_zero,label,projection,contribution] using! size t) u
  rcases h with h|h|h|h
  · exact ⟨0,h.symm⟩
  · exact ⟨1,h.symm⟩
  · exact ⟨2,h.symm⟩
  exact ⟨3,h.symm⟩

theorem fourth : ∀ a b c : Side, a ≠ b → a ≠ c → b ≠ c →
    ∃ d : Side, ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d := by decide +kernel

def slide (a b c : B) (t : ℕ) (x : G) : G :=
  let v := if proj x = 0 then a else if proj x = 1 then b else c
  packed (proj x) (Fin.ofNat 5 (x.val + 5 - v.val + t))

def delta (a b c : B) : ℕ := 15-a.val-b.val-c.val

set_option maxHeartbeats 100000000 in
theorem transport : ∀ a b c : B, ∀ x y : G,
    add (slide a b c 0 x) (slide a b c (delta a b c) y) =
      slide a b c (3*delta a b c) (add x y) := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem onto : ∀ a b c : B, ∀ z, ∃ x, slide a b c (3*delta a b c) x = z := by
  decide +kernel

theorem zeros : ∀ a b c : B,
    slide a b c 0 (packed 0 a) = 0 ∧ slide a b c 0 (packed 1 b) = 5 ∧
    slide a b c 0 (packed 2 c) = 10 := by decide +kernel

theorem split : ∀ x : G, packed (proj x) (residue x) = x := by decide +kernel


theorem arranged (x z : Side → G)
    (all : ∀ c : G, ∃ p : Slot, add (x p.1) (z p.2) = c) :
    ∃ (a b c : B) (d : G), ∀ i, x i = packed 0 a ∨ x i = packed 1 b ∨
      x i = packed 2 c ∨ x i = d := by
  obtain ⟨i,hi⟩ := represented x z all 0
  obtain ⟨j,hj⟩ := represented x z all 1
  obtain ⟨k,hk⟩ := represented x z all 2
  obtain ⟨l,hl⟩ := fourth i j k (by intro h;rw [h,hj] at hi;contradiction)
    (by intro h;rw [h,hk] at hi;contradiction) (by intro h;rw [h,hk] at hj;contradiction)
  refine ⟨residue (x i),residue (x j),residue (x k),x l,?_⟩
  intro u
  rcases hl u with rfl|rfl|rfl|rfl
  · exact Or.inl (by rw [← hi,split])
  · exact Or.inr (Or.inl (by rw [← hj,split]))
  · exact Or.inr (Or.inr (Or.inl (by rw [← hk,split])))
  exact Or.inr (Or.inr (Or.inr rfl))

theorem member_col {x y d : G} (h : x = 0 ∨ x = 5 ∨ x = 10 ∨ x = d) :
    (column d y).testBit (add x y).val = true := by
  rcases h with rfl|rfl|rfl|rfl <;>
    simp [column,bit,Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem member_mask {d e x y : G} {a b c : B} (hx : x = 0 ∨ x = 5 ∨ x = 10 ∨ x = d)
    (hy : y = packed 0 a ∨ y = packed 1 b ∨ y = packed 2 c ∨ y = e) :
    (mask d a b c e).testBit (add x y).val = true := by
  have h := member_col (y:=y) hx
  rcases hy with rfl|rfl|rfl|rfl <;> simp [mask,Nat.testBit_or,h]

theorem obstruction (x z : Side → G)
    (all : ∀ c : G, ∃ p : Slot, add (x p.1) (z p.2) = c) : False := by
  obtain ⟨a,b,c,d,hx⟩ := arranged x z all
  let X i := slide a b c 0 (x i)
  let Z i := slide a b c (delta a b c) (z i)
  let D := slide a b c 0 d
  have rows (i : Side) : X i = 0 ∨ X i = 5 ∨ X i = 10 ∨ X i = D := by
    obtain ⟨hu,hv,hw⟩ := zeros a b c
    unfold X D
    rcases hx i with h|h|h|h <;> simp [h,hu,hv,hw]
  have cover (t : G) : ∃ p : Slot, add (X p.1) (Z p.2) = t := by
    obtain ⟨v,hv⟩ := onto a b c t
    obtain ⟨p,hp⟩ := all v
    refine ⟨p,?_⟩
    unfold X Z
    rw [transport,hp,hv]
  obtain ⟨u,v,w,e,hz⟩ := arranged Z X (by
    intro t
    obtain ⟨⟨i,j⟩,hp⟩ := cover t
    exact ⟨(j,i),(swap _ _).trans hp⟩)
  apply (Nat.not_le_of_lt (checked D u v w e))
  change 2^15-1 ≤ _
  apply Nat.le_of_testBit
  intro i hi
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hi
  obtain ⟨p,hp⟩ := cover ⟨i,hi⟩
  have h := member_mask (rows p.1) (hz p.2)
  rw [hp] at h
  exact h

theorem all_orders (d : ℕ) (residue : d % 30 = 14) :
    ∃ f : Fin (16*d+1) → Fin (16*d+1) → Fin 16,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ x z : Fin 4 → Fin (16*d+1),
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l)) := by
  have fit : Latin.Square.Fits 15 d (d/30) := by unfold Latin.Square.Fits;omega
  exact square.excluded (a:=4) (b:=4) rfl obstruction fit

theorem unbounded (N : ℕ) :
    ∃ (n d : ℕ) (f : Fin n → Fin n → Fin 16),
      n > N ∧ 0 < d ∧ n = 16*d+1 ∧
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ x z : Fin 4 → Fin n,
        ∃ i j k l, (i ≠ k ∨ j ≠ l) ∧ f (x i) (z j) = f (x k) (z l)) := by
  obtain ⟨f,h⟩ := all_orders (30*N+14) (by omega)
  exact ⟨_,_,f,by omega,by omega,rfl,h⟩

end K44

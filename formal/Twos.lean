module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# The twelve-group quotient

Each hexadecimal digit is one entry, read from the least significant
digit. The diagonal is assigned the special colour 11.
-/

namespace Twos
set_option autoImplicit false

abbrev G := Fin 12
abbrev O := Fin 11
abbrev star : G := 11

def row : ℕ → ℕ
  | 0 => 0x81592640a73b
  | 1 => 0x08751a9624b3
  | 2 => 0x5a8062319b47
  | 3 => 0x40618357b92a
  | 4 => 0x392a458b7160
  | 5 => 0x76a201b85394
  | 6 => 0x94087b1532a6
  | 7 => 0xa593b7048612
  | 8 => 0x674b382a1059
  | 9 => 0x13b490a26875
  | 10 => 0x2b3754690a81
  | 11 => 0xb216a9734508
  | _ => 0

def raw (i j : ℕ) := (row i >>> (4*j)) &&& 15

def Q (i j : G) : G := Fin.ofNat 12 (raw i.val j.val)

theorem symmQ : ∀ i j, Q i j = Q j i := by decide +kernel

theorem selfQ : ∀ i, Q i i = star := by decide +kernel

theorem permQ : ∀ i c, ∃ j, ∀ k, Q i k = c ↔ k = j := by decide +kernel

theorem raw_lt : ∀ i j : G, raw i.val j.val < 12 := by decide +kernel

end Twos

namespace Twos
set_option autoImplicit false

def bit (a b : ℕ) := 2 ^ raw a b

def square (a b c d : ℕ) := bit a c ||| bit a d ||| bit b c ||| bit b d

def used (a b c d e f : ℕ) := square a b c d ||| square a b e f ||| square c d e f

def missing (a b c d e f : ℕ) := (used a b c d e f &&& 2047) != 2047

def atLeast (a : ℕ) (p : ℕ → Bool) := (List.range' a (12-a)).all p

def scan (a : ℕ) := atLeast a fun b => atLeast a fun c => atLeast c fun d =>
  atLeast c fun e => atLeast e fun f => missing a b c d e f

set_option maxHeartbeats 6000000 in
theorem all_scans : ∀ a : G, scan a.val = true := by decide +kernel

end Twos

/-!
# Decoding the kernel certificate

The search includes repetitions. This permits sorting each pair and
then sorting the three pairs by their first coordinates without needing
to preserve a separate distinctness hypothesis.
-/

namespace Twos
set_option autoImplicit false

theorem atLeast_spec {a : ℕ} {p : ℕ → Bool} (h : atLeast a p = true)
    {b : G} (le : a ≤ b.val) : p b.val = true := by
  apply List.all_eq_true.mp h
  rw [List.mem_range'_1]
  omega

theorem sorted_missing {a b c d e f : G} (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f)
    (ac : a ≤ c) (ce : c ≤ e) :
    missing a.val b.val c.val d.val e.val f.val = true :=
  atLeast_spec (atLeast_spec (atLeast_spec (atLeast_spec
    (atLeast_spec (all_scans a) ab) ac) cd) ce) ef

theorem omission {m : ℕ} (h : (m &&& 2047) != 2047) :
    ∃ c : O, m.testBit c.val = false := by
  by_contra fail
  have full : (m &&& 2047) = 2047 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,show 2047 = (2:ℕ)^11-1 by decide,Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 11
    · have gi : m.testBit i = true := by
        cases hh : m.testBit i with
        | true => rfl
        | false => exact False.elim (fail ⟨⟨i,hi⟩,hh⟩)
      simp [gi]
    simp [hi]
  exact (bne_iff_ne.mp h) full

theorem bit_omits {a b : G} {c : O} (h : (bit a.val b.val).testBit c.val = false) :
    Q a b ≠ c.castSucc := by
  intro eq
  have value : raw a.val b.val = c.val := by
    have := congrArg Fin.val eq
    simpa [Q,Fin.ofNat, Nat.mod_eq_of_lt (raw_lt a b)] using this
  simp [bit,value] at h

abbrev Part := Fin 2 → G

def Avoid (x y : Part) (c : O) := ∀ i j, Q (x i) (y j) ≠ c.castSucc

def Excluded (x y z : Part) := ∃ c, Avoid x y c ∧ Avoid x z c ∧ Avoid y z c

theorem binary (i : Fin 2) : i = 0 ∨ i = 1 := by omega

theorem square_omits {x y : Part} {c : O}
    (h : (square (x 0).val (x 1).val (y 0).val (y 1).val).testBit c.val = false) :
    Avoid x y c := by
  simp only [square,Nat.testBit_or,Bool.or_eq_false_iff] at h
  intro i j
  rcases binary i with rfl|rfl <;> rcases binary j with rfl|rfl
  · exact bit_omits h.1.1.1
  · exact bit_omits h.1.1.2
  · exact bit_omits h.1.2
  exact bit_omits h.2

variable {x y z : Part} {c : O}

theorem checked (hx : x 0 ≤ x 1) (hy : y 0 ≤ y 1) (hz : z 0 ≤ z 1)
    (xy : x 0 ≤ y 0) (yz : y 0 ≤ z 0) : Excluded x y z := by
  obtain ⟨c,hc⟩ := omission (sorted_missing hx hy hz xy yz)
  simp only [used,Nat.testBit_or,Bool.or_eq_false_iff] at hc
  exact ⟨c,square_omits hc.1.1,square_omits hc.1.2,square_omits hc.2⟩

theorem Avoid.swap (h : Avoid x y c) : Avoid y x c := by
  intro i j
  rw [symmQ]
  exact h _ _

theorem Excluded.first (h : Excluded x y z) : Excluded y x z := by
  obtain ⟨i,xy,xz,yz⟩ := h
  exact ⟨i,xy.swap,yz,xz⟩

theorem Excluded.last (h : Excluded x y z) : Excluded x z y := by
  obtain ⟨i,xy,xz,yz⟩ := h
  exact ⟨i,xz,xy,yz.swap⟩

theorem sorted_parts (hx : x 0 ≤ x 1) (hy : y 0 ≤ y 1) (hz : z 0 ≤ z 1) :
    Excluded x y z := by
  rcases le_total (x 0) (y 0) with xy|yx
  · rcases le_total (y 0) (z 0) with yz|zy
    · exact checked hx hy hz xy yz
    rcases le_total (x 0) (z 0) with xz|zx
    · exact (checked hx hz hy xz zy).last
    exact (checked hz hx hy zx xy).first.last
  rcases le_total (x 0) (z 0) with xz|zx
  · exact (checked hy hx hz yx xz).first
  rcases le_total (y 0) (z 0) with yz|zy
  · exact (checked hy hz hx yz zx).last.first
  exact (checked hz hy hx zy yx).first.last.first

def Sorts (x p : Part) := p 0 ≤ p 1 ∧ ∀ i, ∃ j, x i = p j

theorem sorted (x : Part) : ∃ p, Sorts x p := by
  rcases le_total (x 0) (x 1) with le|ge
  · exact ⟨x,le,fun i => ⟨i,rfl⟩⟩
  let p : Part := fun i => if i = 0 then x 1 else x 0
  refine ⟨p,ge,?_⟩
  intro i
  rcases binary i with rfl|rfl
  · exact ⟨1,rfl⟩
  exact ⟨0,rfl⟩

theorem Avoid.restore {p q : Part} (h : Avoid p q c) (hx : Sorts x p) (hy : Sorts y q) :
    Avoid x y c := by
  intro i j
  obtain ⟨k,hk⟩ := hx.2 i
  obtain ⟨l,hl⟩ := hy.2 j
  rw [hk,hl]
  exact h _ _

theorem quotient_exclusion (x y z : Part) : Excluded x y z := by
  obtain ⟨_,hx⟩ := sorted x
  obtain ⟨_,hy⟩ := sorted y
  obtain ⟨_,hz⟩ := sorted z
  obtain ⟨i,xy,xz,yz⟩ := sorted_parts hx.1 hy.1 hz.1
  exact ⟨i,xy.restore hx hy,xz.restore hx hz,yz.restore hy hz⟩

end Twos

/-!
# Explicit groups for an arbitrary parameter

Ordinary group i has s blocks, each of size s−1. The distinguished
group consists of eleven disjoint s-sets and the remaining spare
vertices. The index of a block determines exactly one gate into the
distinguished group. Edges to the gate have the special colour.
-/

namespace Twos
set_option autoImplicit false

abbrev degree (s : ℕ) := s*(s-1)
abbrev order (s : ℕ) := 12*degree s+1
abbrev spare (s : ℕ) := s*(s-12)+1
abbrev Outer (s : ℕ) := O × Fin s × Fin (s-1)
abbrev Hub (s : ℕ) := (O × Fin s) ⊕ Fin (spare s)
abbrev Vertex (s : ℕ) := Outer s ⊕ Hub s

variable {s : ℕ}

theorem size_identity (hs : 12 ≤ s) : 11*s+spare s = degree s+1 := by
  unfold degree spare
  have eq : s-1 = 11+(s-12) := by omega
  rw [eq]
  ring

theorem size_hub (hs : 12 ≤ s) : Fintype.card (Hub s) = degree s+1 := by
  simpa [Hub,O] using size_identity hs

theorem size_vertex (hs : 12 ≤ s) : Fintype.card (Vertex s) = order s := by
  rw [Fintype.card_sum,size_hub hs]
  simp only [Outer,O,Fintype.card_prod,Fintype.card_fin,order,degree]
  ring

theorem not_star (g : O) : g.castSucc ≠ star := by
  intro hx
  have ht : g.val = 11 := congrArg Fin.val hx
  omega

def gate (x : Outer s) : Hub s := Sum.inl (x.1,x.2.1)

def tag : Hub s → G
  | .inl y => y.1.castSucc
  | .inr _ => star

def project : Vertex s → G
  | .inl x => x.1.castSucc
  | .inr _ => star

def bridge (x : Outer s) (y : Hub s) : G :=
  if gate x = y then star else Q x.1.castSucc star

def internal (x y : Hub s) : G :=
  if tag x = tag y ∧ x ≠ y then Q star (tag x) else star

def colour : Vertex s → Vertex s → G
  | .inl x, .inl y => Q x.1.castSucc y.1.castSucc
  | .inl x, .inr y => bridge x y
  | .inr x, .inl y => bridge y x
  | .inr x, .inr y => internal x y

theorem internal_symm (x y : Hub s) : internal x y = internal y x := by
  unfold internal
  by_cases h : tag x = tag y
  · simp [h,ne_comm (a:=x)]
  simp [h,Ne.symm h]

theorem symmetric (x y : Vertex s) : colour x y = colour y x := by
  cases x <;> cases y
  · exact symmQ _ _
  · rfl
  · rfl
  exact internal_symm _ _

theorem diagonal (x : Vertex s) : colour x x = star := by
  cases x with
  | inl x => exact selfQ _
  | inr x => simp [colour,internal]

/-- At each vertex, at most one ordinary colour goes to any one group. -/
def ordinary : Vertex s → G → G
  | .inl x, g => Q x.1.castSucc g
  | .inr x, g => if g = star then Q star (tag x) else Q star g

theorem narrow (x y : Vertex s) (h : colour x y ≠ star) :
    colour x y = ordinary x (project y) := by
  cases x with
  | inl x =>
    cases y with
    | inl y => rfl
    | inr y => simp only [colour,bridge,ordinary,project] at *;split <;> simp_all
  | inr x =>
    cases y with
    | inl y =>
      have ne : gate y ≠ x := fun he => h (by simp [colour,bridge,he])
      simp [colour,ordinary,bridge,project,ne,not_star,symmQ y.1.castSucc star]
    | inr y =>
      have same : tag x = tag y ∧ x ≠ y := by
        by_contra fail
        exact h (by simp [colour,internal,fail])
      simp [colour,internal,project,ordinary,same]

theorem original (x y : Vertex s) (sep : project x ≠ project y)
    (h : colour x y ≠ star) : colour x y = Q (project x) (project y) := by
  rw [narrow x y h]
  cases x with
  | inl _ => rfl
  | inr _ =>
    change star ≠ project y at sep
    exact ite_eq_right (Ne.symm sep)

end Twos

/-!
# Colour counts and the changes at the gates

A signed indicator permits exact cancellation of each recolouring,
including the special colour.
-/

namespace Twos
open Finset
set_option autoImplicit false

def hit (c k : G) : ℤ := if k = c then 1 else 0
def changeAt (c g : G) := hit c star - hit c (Q star g)

variable {s : ℕ}

theorem row_total (i c : G) :
    (∑ j : O, hit c (Q i j.castSucc)) + hit c (Q i star) = 1 := by
  have full : (∑ j : G, hit c (Q i j)) = 1 := by
    obtain ⟨j,hj⟩ := permQ i c
    simp [hit,hj]
  rw [Fin.sum_univ_castSucc (n:=11)] at full
  exact full

theorem weighted (i c : G) (d : ℕ) :
    (d:ℤ)*(∑ j : O, hit c (Q i j.castSucc)) + d*hit c (Q i star) = d := by
  rw [← mul_add,row_total,mul_one]

theorem sum_outer (f : O → ℤ) (s : ℕ) :
    (∑ x : Outer s, f x.1) = (degree s:ℤ)*∑ i, f i := by
  rw [Fintype.sum_prod_type]
  simp [degree,mul_sum]

theorem bridge_outer (hs : 12 ≤ s) (x : Outer s) (c : G) :
    (∑ y : Hub s, hit c (bridge x y)) =
      (degree s:ℤ)*hit c (Q x.1.castSucc star) + hit c star := by
  have bridge_eq : ∀ y, hit c (bridge x y) = hit c (Q x.1.castSucc star) +
      (if y = gate x then hit c star - hit c (Q x.1.castSucc star) else 0) := by
    intro y
    by_cases h : y = gate x
    · simp [bridge,h]
    simp [bridge,h,Ne.symm h]
  simp only [bridge_eq,sum_add_distrib]
  rw [sum_const,card_univ,size_hub hs,nsmul_eq_mul,Fintype.sum_ite_eq']
  push_cast
  ring

theorem bridge_delta (x : Outer s) (y : Hub s) (c : G) :
    hit c (bridge x y) = hit c (Q star x.1.castSucc) +
      if gate x = y then changeAt c (tag y) else 0 := by
  by_cases h : gate x = y
  · subst y
    simp [bridge,changeAt,gate,tag]
  simp [bridge,h,symmQ x.1.castSucc star]

theorem sum_gates (y : Hub s) (c : G) :
    (∑ x : Outer s, if gate x = y then changeAt c (tag y) else (0:ℤ)) =
      ((s-1:ℕ):ℤ)*changeAt c (tag y) := by
  cases y with
  | inl v =>
    obtain ⟨g,i⟩ := v
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_prod_type,gate,ite_and]
    rw [Finset.sum_comm]
    simp
  | inr v =>
    simp [gate,changeAt,tag,selfQ]

theorem bridge_hub (y : Hub s) (c : G) :
    (∑ x : Outer s, hit c (bridge x y)) =
      (degree s:ℤ)*(∑ j : O, hit c (Q star j.castSucc)) +
      ((s-1:ℕ):ℤ)*changeAt c (tag y) := by
  simp only [bridge_delta,sum_add_distrib]
  rw [sum_gates,sum_outer (fun j => hit c (Q star j.castSucc))]

end Twos

/-!
# Balance for all parameters s ≥ 12
-/

namespace Twos
open Finset
set_option autoImplicit false

variable {s : ℕ}

theorem internal_delta (x y : Hub s) (c : G) :
    hit c (internal x y) = hit c star -
      (if tag x = tag y then changeAt c (tag x) else 0) +
      (if y = x then changeAt c (tag x) else 0) := by
  by_cases h : y = x
  · simp [h,internal]
  by_cases ht : tag x = tag y
  · simp [internal,Ne.symm h,h,ht,changeAt]
  simp [internal,h,ht]

theorem sum_tag (x : Hub s) (c : G) :
    (∑ y : Hub s, if tag x = tag y then changeAt c (tag x) else (0:ℤ)) =
      (s:ℤ)*changeAt c (tag x) := by
  cases x with
  | inl v =>
    obtain ⟨g,i⟩ := v
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp [tag,not_star]
  | inr v =>
    simp [tag,changeAt,selfQ]

theorem within_hub (hs : 12 ≤ s) (x : Hub s) (c : G) :
    (∑ y : Hub s, hit c (internal x y)) = ((degree s:ℤ)+1)*hit c star -
      ((s-1:ℕ):ℤ)*changeAt c (tag x) := by
  simp only [internal_delta,sum_add_distrib,sum_sub_distrib]
  rw [sum_tag,sum_const,card_univ,size_hub hs,nsmul_eq_mul,Fintype.sum_ite_eq']
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one]
  ring

theorem total (hs : 12 ≤ s) (x : Vertex s) (c : G) :
    (∑ y, hit c (colour x y)) = (degree s:ℤ)+hit c star := by
  rw [Fintype.sum_sum_type]
  cases x with
  | inl x =>
    change (∑ y : Outer s, hit c (Q x.1.castSucc y.1.castSucc)) +
      (∑ y : Hub s, hit c (bridge x y)) = _
    rw [bridge_outer hs,sum_outer (fun j => hit c (Q x.1.castSucc j.castSucc)),
      ← add_assoc,weighted]
  | inr x =>
    change (∑ y : Outer s, hit c (bridge y x)) + (∑ y : Hub s, hit c (internal x y)) = _
    rw [bridge_hub,within_hub hs]
    have eq := weighted star c (degree s)
    rw [selfQ] at eq
    linarith

def Balanced {V : Type} [Fintype V] [DecidableEq V] (f : V → V → G) (d : ℕ) :=
  ∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d

theorem balance_of_total {V : Type} [Fintype V] [DecidableEq V] {f : V → V → G} {d : ℕ}
    (diag : ∀ x, f x x = star)
    (tally : ∀ x c, (∑ y, hit c (f x y)) = (d:ℤ)+hit c star) :
    Balanced f d := by
  intro x c
  have eq : ∀ y, hit c (f x y) =
      (if y ≠ x ∧ f x y = c then (1:ℤ) else 0) +
      (if y = x then hit c star else 0) := by
    intro y
    by_cases h : y = x
    · simp [h,diag]
    simp [h,hit]
  have sum := tally x c
  simp only [eq,sum_add_distrib] at sum
  rw [Fintype.sum_ite_eq',← natCast_card_filter] at sum
  omega

theorem balanced (hs : 12 ≤ s) : Balanced (colour (s:=s)) (degree s) :=
  balance_of_total diagonal (total hs)

end Twos

/-!
# The rainbow condition and the projection argument

Nodes in different parts are adjacent. The equality of the colours of
two such edges in a rainbow copy forces equality as unordered edges.
-/

namespace Twos
open Finset
set_option autoImplicit false

abbrev Node := Fin 3 × Fin 2

def Rainbow {V : Type} (f : V → V → G) (v : Node → V) :=
  ∀ i j k l : Node, i.1 ≠ j.1 → k.1 ≠ l.1 → f (v i) (v j) = f (v k) (v l) →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)

def edges : Finset (Node × Node) := univ.filter fun e => e.1.1 < e.2.1

theorem edge_count : #edges = 12 := by decide +kernel

theorem Rainbow.every {V : Type} {f : V → V → G} {v : Node → V} (h : Rainbow f v)
    (c : G) : ∃ i j : Node, i.1 < j.1 ∧ f (v i) (v j) = c := by
  let paint (e : Node × Node) := f (v e.1) (v e.2)
  have size : #(edges.image paint) = 12 := by
    refine (card_image_of_injOn ?_).trans edge_count
    rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
    have ij : i.1 < j.1 := (mem_filter.mp hij).2
    have kl : k.1 < l.1 := (mem_filter.mp hkl).2
    rcases h i j k l ij.ne kl.ne he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact False.elim (lt_asymm ij kl)
  have full : edges.image paint = univ := eq_univ_of_card _ (by simpa [G] using size)
  obtain ⟨⟨i,j⟩,hij,eq⟩ := mem_image.mp (show c ∈ edges.image paint by rw [full];simp)
  exact ⟨i,j,(mem_filter.mp hij).2,eq⟩

theorem third_part : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide +kernel

variable {s : ℕ} {v : Node → Vertex s}

theorem Rainbow.injective_projection (h : Rainbow colour v) :
    Function.Injective (fun i => project (v i)) := by
  intro i j same
  change project (v i) = project (v j) at same
  by_contra diff
  obtain ⟨k,ki,kj⟩ := third_part i.1 j.1
  have special : ∀ a : Fin 2, ∃ x : Node, k ≠ x.1 ∧ colour (v (k,a)) (v x) = star := by
    intro a
    by_cases hi : colour (v (k,a)) (v i) = star
    · exact ⟨i,ki,hi⟩
    by_cases hj : colour (v (k,a)) (v j) = star
    · exact ⟨j,kj,hj⟩
    have eq : colour (v (k,a)) (v i) = colour (v (k,a)) (v j) := by
      rw [narrow _ _ hi,narrow _ _ hj,same]
    rcases h (k,a) i (k,a) j ki kj eq with good|bad
    · exact False.elim (diff good.2)
    exact False.elim (kj (congrArg Prod.fst bad.1))
  obtain ⟨x,hx,cx⟩ := special 0
  obtain ⟨y,hy,cy⟩ := special 1
  rcases h (k,0) x (k,1) y hx hy (cx.trans cy.symm) with good|bad
  · exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd good.1)
  exact hy (congrArg Prod.fst bad.1)

theorem no_rainbow (v : Node → Vertex s) : ¬ Rainbow colour v := by
  intro rainbow
  let f (i : Fin 3) : Part := fun j => project (v (i,j))
  obtain ⟨c,xy,xz,yz⟩ := quotient_exclusion (f 0) (f 1) (f 2)
  obtain ⟨⟨i,a⟩,⟨j,b⟩,lt,eq⟩ := rainbow.every c.castSucc
  change i < j at lt
  have sep : project (v (i,a)) ≠ project (v (j,b)) :=
    fun he => lt.ne (congrArg Prod.fst (rainbow.injective_projection he))
  have hs : colour (v (i,a)) (v (j,b)) ≠ star := eq ▸ not_star c
  rw [original _ _ sep hs] at eq
  rcases (show i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact xy _ _ eq
  · exact xz _ _ eq
  exact yz _ _ eq

end Twos

/-!
# A balanced colouring of the prescribed complete graph

The explicit finite sum of groups is transported to the usual vertex
set. The final statement is independent of the construction vocabulary.
-/

namespace Twos
open Finset
set_option autoImplicit false

variable {s : ℕ}

theorem size_exact (hs : 12 ≤ s) : Fintype.card (Vertex s) = 12*s*(s-1)+1 := by
  rw [size_vertex hs,order,degree,mul_assoc]

noncomputable def number (hs : 12 ≤ s) : Vertex s ≃ Fin (12*s*(s-1)+1) :=
  Fintype.equivFinOfCardEq (size_exact hs)

noncomputable def painted (hs : 12 ≤ s) (x y : Fin (12*s*(s-1)+1)) : G :=
  colour ((number hs).symm x) ((number hs).symm y)

theorem numbered_balance (hs : 12 ≤ s) : Balanced (painted hs) (degree s) := by
  refine balance_of_total (f:=painted hs) (fun x => diagonal ((number hs).symm x)) ?_
  intro x c
  rw [← total hs ((number hs).symm x) c]
  exact Fintype.sum_equiv (number hs).symm _ _ (fun _ => rfl)

/-- Vertices of the pattern are indexed by (part, position). Every
map into the host has two distinct cross edges of the same colour.
In particular this holds for every injective map. -/
theorem collision (hs : 12 ≤ s) (v : Fin 3 × Fin 2 → Fin (12*s*(s-1)+1)) :
    ∃ i j k l : Fin 3 × Fin 2, i.1 ≠ j.1 ∧ k.1 ≠ l.1 ∧
      ¬ (i = k ∧ j = l) ∧ ¬ (i = l ∧ j = k) ∧
      painted hs (v i) (v j) = painted hs (v k) (v l) := by
  by_contra fail
  apply no_rainbow ((number hs).symm ∘ v)
  intro i j k l ij kl he
  by_cases a : i = k ∧ j = l
  · exact Or.inl a
  right
  by_contra b
  exact fail ⟨i,j,k,l,ij,kl,a,b,he⟩

/-- A symmetric colour function on all pairs specifies an edge
colouring of the complete graph by ignoring the diagonal. Every one
of the twelve colours occurs exactly s(s−1) times at each vertex.
No copy of the complete tripartite graph with two vertices per part
is rainbow, even if the labels of the six vertices are arbitrary. -/
theorem balanced_without_rainbow (s : ℕ) (hs : 12 ≤ s) :
    ∃ f : Fin (12*s*(s-1)+1) → Fin (12*s*(s-1)+1) → Fin 12,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = s*(s-1)) ∧
      (∀ v : Fin 3 × Fin 2 → Fin (12*s*(s-1)+1), Function.Injective v →
        ∃ i j k l : Fin 3 × Fin 2, i.1 ≠ j.1 ∧ k.1 ≠ l.1 ∧
          ¬ (i = k ∧ j = l) ∧ ¬ (i = l ∧ j = k) ∧
          f (v i) (v j) = f (v k) (v l)) :=
  ⟨painted hs,fun _ _ => symmetric _ _,numbered_balance hs,fun v _ => collision hs v⟩

/-- The family contains counterexamples past every size threshold. -/
theorem arbitrarily_large (N : ℕ) :
    ∃ n d : ℕ, N < n ∧ n = 12*d+1 ∧ 0 < d ∧
      ∃ f : Fin n → Fin n → Fin 12,
        (∀ x y, f x y = f y x) ∧
        (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
        (∀ v : Fin 3 × Fin 2 → Fin n, Function.Injective v →
          ∃ i j k l : Fin 3 × Fin 2, i.1 ≠ j.1 ∧ k.1 ≠ l.1 ∧
            ¬ (i = k ∧ j = l) ∧ ¬ (i = l ∧ j = k) ∧
            f (v i) (v j) = f (v k) (v l)) := by
  let s := N+12
  have large : 12 ≤ s := by unfold s;omega
  have bigger : N < s := by unfold s;omega
  have gain : s ≤ s*(s-1) := Nat.le_mul_of_pos_right _ (by omega)
  have size : 12*s*(s-1)+1 = 12*(s*(s-1))+1 := by rw [mul_assoc]
  exact ⟨_,s*(s-1),by omega,size,by omega,balanced_without_rainbow s large⟩

end Twos

module

public import Twos

@[expose] public section

/-!
# Choosing directed incidences of a simple graph

A pair and its reversal are used together. The number of incidences
can be any even number up to s(s−1).
-/

namespace TwosEven
open Finset
set_option autoImplicit false

theorem sufficient_capacity (t d : ℕ) (positive : 0 < t) (large : t*(t+2) ≤ d+1) :
    t*((d+1)/t) ≤ d+1 ∧ d ≤ ((d+1)/t)*((d+1)/t-1) := by
  let s := (d+1)/t
  have lower : t+2 ≤ s := (Nat.le_div_iff_mul_le positive).mpr (by rw [mul_comm];exact large)
  have rem := Nat.mod_lt (d+1) positive
  have eq : (d+1)%t + t*s = d+1 := Nat.mod_add_div _ _
  have bound := Nat.mul_le_mul_left s (show t+1 ≤ s-1 by omega)
  rw [mul_add,mul_one,mul_comm s t] at bound
  change t*s ≤ d+1 ∧ d ≤ s*(s-1)
  omega

variable {s d : ℕ}

abbrev Oriented (s : ℕ) := Fin s × Fin s

def back (E : Finset (Oriented s)) : Finset (Oriented s) := E.image Prod.swap

def up (s : ℕ) := univ.filter (fun e : Oriented s => e.1 < e.2)

theorem mem_up (x : Oriented s) : x ∈ up s ↔ x.1 < x.2 := by simp [up]

theorem mem_back {E : Finset (Oriented s)} {x : Oriented s} :
    x ∈ back E ↔ x.swap ∈ E := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hy
  intro hx
  exact mem_image.mpr ⟨_,hx,rfl⟩

theorem back_card (E : Finset (Oriented s)) : #(back E) = #E :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.swap h)

theorem back_disjoint {E : Finset (Oriented s)} (sub : E ⊆ up s) :
    Disjoint E (back E) := by
  refine disjoint_left.mpr ?_
  intro x hx hx'
  exact lt_asymm ((mem_up _).mp (sub hx)) ((mem_up _).mp (sub (mem_back.mp hx')))

theorem up_card (s : ℕ) : #(up s) + #(up s) + s = s*s := by
  let D := univ.image (fun i : Fin s => (i,i))
  have diag : ∀ x : Oriented s, x ∈ D ↔ x.1 = x.2 := by
    rintro ⟨i,j⟩
    simp [D]
  have size : #D = s := by
    unfold D
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp
  have dis : Disjoint (up s ∪ back (up s)) D := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    have eq := (diag _).mp hx'
    rcases mem_union.mp hx with a|a
    · exact ((mem_up _).mp a).ne eq
    exact ((mem_up _).mp (mem_back.mp a)).ne eq.symm
  have all : up s ∪ back (up s) ∪ D = univ := by
    ext x
    rw [mem_union,mem_union,mem_back,mem_up,mem_up,diag]
    exact iff_of_true (by
      rcases lt_trichotomy x.1 x.2 with lt|eq|gt
      · exact Or.inl (Or.inl lt)
      · exact Or.inr eq
      exact Or.inl (Or.inr gt)) (mem_univ _)
  have eq := congrArg Finset.card all
  rw [card_union_of_disjoint dis,card_union_of_disjoint (back_disjoint (Subset.refl _)),
    back_card,size] at eq
  simpa [Oriented] using eq

structure Plan (d s : ℕ) where
  arrows : Finset (Oriented s)
  size : #arrows = d
  free : ∀ e ∈ arrows, e.1 ≠ e.2
  swap : ∀ e ∈ arrows, e.swap ∈ arrows
  capacity : 11*s ≤ d+1

theorem exists_plan (parity : Even d) (capacity : 11*s ≤ d+1)
    (room : d ≤ s*(s-1)) : Nonempty (Plan d s) := by
  obtain ⟨a,ha⟩ := parity
  have size := up_card s
  have sh : s*(s-1)+s = s*s := by
    cases s with
    | zero => rfl
    | succ s => simp only [Nat.succ_sub_one];ring
  obtain ⟨E,sub,card⟩ := exists_subset_card_eq (show a ≤ #(up s) by omega)
  refine ⟨E ∪ back E,?_,?_,?_,capacity⟩
  · rw [card_union_of_disjoint (back_disjoint sub),back_card,card,ha]
  · intro e he
    rcases mem_union.mp he with h|h
    · exact ((mem_up _).mp (sub h)).ne
    exact Ne.symm ((mem_up _).mp (sub (mem_back.mp h))).ne
  intro e he
  rcases mem_union.mp he with h|h
  · exact mem_union.mpr (Or.inr (mem_back.mpr h))
  exact mem_union.mpr (Or.inl (mem_back.mp h))

theorem plan_large (large : 142 ≤ d) (parity : Even d) :
    Nonempty (Plan d ((d+1)/11)) := by
  obtain ⟨cap,room⟩ := sufficient_capacity 11 d (by decide) (by omega)
  exact exists_plan parity cap room

end TwosEven

/-!
# Reversing incidences

At an active vertex of the distinguished group, incoming changes from
an ordinary group correspond bijectively to incident edges recoloured
inside the distinguished group.
-/

namespace TwosEven
open Finset Twos
set_option autoImplicit false

variable {s d : ℕ}

abbrev Outer (P : Plan d s) := O × ↥P.arrows
abbrev Hub (d s : ℕ) := (O × Fin s) ⊕ Fin (d+1-11*s)
abbrev Vertex (P : Plan d s) := Outer P ⊕ Hub d s

theorem size_hub (P : Plan d s) : Fintype.card (Hub d s) = d+1 := by
  have := P.capacity
  simp [Hub,O]
  omega

theorem size_vertex (P : Plan d s) : Fintype.card (Vertex P) = 12*d+1 := by
  rw [Fintype.card_sum,size_hub P]
  simp [Outer,O,P.size]
  omega

variable {P : Plan d s}

def tag : Hub d s → G
  | .inl y => y.1.castSucc
  | .inr _ => star

def gate (x : Outer P) : Hub d s := Sum.inl (x.1,x.2.val.1)
def other (x : Outer P) : Hub d s := Sum.inl (x.1,x.2.val.2)
def reverse (x : Outer P) : Outer P := (x.1,⟨x.2.val.swap,P.swap _ x.2.property⟩)

theorem endpoints (x y : Outer P) (ha : gate x = gate y) (hb : other x = other y) :
    x = y := by
  have a := Sum.inl.inj ha
  have b := Sum.inl.inj hb
  have ha₁ := congrArg Prod.fst a
  have ha₂ := congrArg Prod.snd a
  have hb₂ := congrArg Prod.snd b
  exact Prod.ext ha₁ (Subtype.ext (Prod.ext ha₂ hb₂))

def hits (P : Plan d s) (x : Hub d s) := univ.filter (fun v : Outer P => gate v = x)
def partners (P : Plan d s) (x : Hub d s) := (hits P x).image other

theorem at_gate {x : Hub d s} {v : Outer P} :
    v ∈ hits P x ↔ gate v = x := by simp [hits]

theorem partners_card (P : Plan d s) (x : Hub d s) : #(partners P x) = #(hits P x) :=
  card_image_of_injOn (fun _ hv _ hw he =>
    endpoints _ _ ((at_gate.mp hv).trans (at_gate.mp hw).symm) he)

theorem reciprocal {x y : Hub d s} (h : y ∈ partners P x) : x ∈ partners P y := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨reverse v,at_gate.mpr rfl,at_gate.mp hv⟩

theorem same_tag {x y : Hub d s} (h : y ∈ partners P x) : tag y = tag x := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  rw [← at_gate.mp hv]
  rfl

theorem loopless (P : Plan d s) (x : Hub d s) : x ∉ partners P x := by
  intro h
  obtain ⟨v,hv,hx⟩ := mem_image.mp h
  have he := (at_gate.mp hv).trans hx.symm
  exact P.free _ v.2.property (congrArg Prod.snd (Sum.inl.inj he))

end TwosEven

/-!
# Colouring using a simple graph in each active set
-/

namespace TwosEven
open Finset Twos
set_option autoImplicit false

variable {s d : ℕ} {P : Plan d s}

def project : Vertex P → G
  | .inl x => x.1.castSucc
  | .inr _ => star

def bridge (x : Outer P) (y : Hub d s) : G :=
  if gate x = y then star else Q x.1.castSucc star

def internal (P : Plan d s) (x y : Hub d s) : G :=
  if y ∈ partners P x then Q star (tag x) else star

def colour (P : Plan d s) : Vertex P → Vertex P → G
  | .inl x, .inl y => Q x.1.castSucc y.1.castSucc
  | .inl x, .inr y => bridge x y
  | .inr x, .inl y => bridge y x
  | .inr x, .inr y => internal P x y

theorem internal_symm (P : Plan d s) (x y : Hub d s) :
    internal P x y = internal P y x := by
  by_cases h : y ∈ partners P x
  · simp [internal,h,reciprocal h,same_tag h]
  have h' : x ∉ partners P y := fun he => h (reciprocal he)
  simp [internal,h,h']

theorem symmetric (P : Plan d s) (x y : Vertex P) : colour P x y = colour P y x := by
  cases x <;> cases y
  · exact symmQ _ _
  · rfl
  · rfl
  exact internal_symm P _ _

theorem diagonal (P : Plan d s) (x : Vertex P) : colour P x x = star := by
  cases x with
  | inl x => exact selfQ _
  | inr x => simp [colour,internal,loopless]

def ordinary : Vertex P → G → G
  | .inl x, g => Q x.1.castSucc g
  | .inr x, g => if g = star then Q star (tag x) else Q star g

theorem narrow (x y : Vertex P) (h : colour P x y ≠ star) :
    colour P x y = ordinary x (project y) := by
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
      have same : y ∈ partners P x := by
        by_contra fail
        exact h (by simp [colour,internal,fail])
      simp [colour,internal,project,ordinary,same]

theorem original (x y : Vertex P) (sep : project x ≠ project y)
    (h : colour P x y ≠ star) : colour P x y = Q (project x) (project y) := by
  rw [narrow x y h]
  cases x with
  | inl _ => rfl
  | inr _ =>
    change star ≠ project y at sep
    exact ite_eq_right (Ne.symm sep)

end TwosEven

/-!
# Balance without any regularity assumption on the auxiliary graph
-/

namespace TwosEven
open Finset Twos
set_option autoImplicit false

variable {s d : ℕ} {P : Plan d s}

theorem sum_outer (P : Plan d s) (f : O → ℤ) :
    (∑ x : Outer P, f x.1) = (d:ℤ)*∑ i, f i := by
  rw [Fintype.sum_prod_type]
  simp [mul_sum,P.size]

theorem bridge_outer (x : Outer P) (c : G) :
    (∑ y : Hub d s, hit c (bridge x y)) =
      (d:ℤ)*hit c (Q x.1.castSucc star) + hit c star := by
  have bridge_eq : ∀ y, hit c (bridge x y) = hit c (Q x.1.castSucc star) +
      (if y = gate x then hit c star - hit c (Q x.1.castSucc star) else 0) := by
    intro y
    by_cases h : y = gate x
    · simp [bridge,h]
    simp [bridge,h,Ne.symm h]
  simp only [bridge_eq,sum_add_distrib]
  rw [sum_const,card_univ,size_hub P,nsmul_eq_mul,Fintype.sum_ite_eq']
  push_cast
  ring

theorem bridge_delta (x : Outer P) (y : Hub d s) (c : G) :
    hit c (bridge x y) = hit c (Q star x.1.castSucc) +
      if gate x = y then changeAt c (tag y) else 0 := by
  by_cases h : gate x = y
  · subst y
    simp [bridge,changeAt,gate,tag]
  simp [bridge,h,symmQ x.1.castSucc star]

theorem bridge_hub (P : Plan d s) (y : Hub d s) (c : G) :
    (∑ x : Outer P, hit c (bridge x y)) =
      (d:ℤ)*(∑ j : O, hit c (Q star j.castSucc)) +
      (#(hits P y):ℤ)*changeAt c (tag y) := by
  simp only [bridge_delta,sum_add_distrib]
  rw [sum_outer P (fun j => hit c (Q star j.castSucc)),← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem internal_delta (P : Plan d s) (x y : Hub d s) (c : G) :
    hit c (internal P x y) = hit c star -
      (if y ∈ partners P x then changeAt c (tag x) else 0) := by
  by_cases h : y ∈ partners P x
  · simp [internal,h,changeAt]
  simp [internal,h]

theorem within_hub (P : Plan d s) (x : Hub d s) (c : G) :
    (∑ y : Hub d s, hit c (internal P x y)) = ((d:ℤ)+1)*hit c star -
      (#(hits P x):ℤ)*changeAt c (tag x) := by
  simp only [internal_delta,sum_sub_distrib]
  rw [sum_const,card_univ,size_hub P,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
  simp [partners_card]

theorem total (P : Plan d s) (x : Vertex P) (c : G) :
    (∑ y, hit c (colour P x y)) = (d:ℤ)+hit c star := by
  rw [Fintype.sum_sum_type]
  cases x with
  | inl x =>
    change (∑ y : Outer P, hit c (Q x.1.castSucc y.1.castSucc)) +
      (∑ y : Hub d s, hit c (bridge x y)) = _
    rw [bridge_outer,sum_outer P (fun j => hit c (Q x.1.castSucc j.castSucc)),
      ← add_assoc,weighted]
  | inr x =>
    change (∑ y : Outer P, hit c (bridge y x)) + (∑ y : Hub d s, hit c (internal P x y)) = _
    rw [bridge_hub,within_hub]
    have eq := weighted star c d
    rw [selfQ] at eq
    linarith

theorem balanced (P : Plan d s) : Balanced (colour P) d :=
  balance_of_total (diagonal P) (total P)

end TwosEven

/-!
# Projection and transport for arbitrary auxiliary graphs
-/

namespace TwosEven
open Finset Twos
set_option autoImplicit false

theorem projection {V : Type} {v : Node → V} {f : V → V → G}
    (ρ : V → G) (thin : ∀ x y z, ρ y = ρ z → f x y ≠ star → f x z ≠ star → f x y = f x z)
    (h : Rainbow f v) : Function.Injective (ρ ∘ v) := by
  intro i j same
  by_contra diff
  obtain ⟨k,ki,kj⟩ := third_part i.1 j.1
  have special : ∀ a : Fin 2, ∃ x : Node, k ≠ x.1 ∧ f (v (k,a)) (v x) = star := by
    intro a
    by_cases hi : f (v (k,a)) (v i) = star
    · exact ⟨i,ki,hi⟩
    by_cases hj : f (v (k,a)) (v j) = star
    · exact ⟨j,kj,hj⟩
    rcases h (k,a) i (k,a) j ki kj (thin _ _ _ same hi hj) with good|bad
    · exact False.elim (diff good.2)
    exact False.elim (kj (congrArg Prod.fst bad.1))
  obtain ⟨x,hx,cx⟩ := special 0
  obtain ⟨y,hy,cy⟩ := special 1
  rcases h (k,0) x (k,1) y hx hy (cx.trans cy.symm) with good|bad
  · exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd good.1)
  exact hy (congrArg Prod.fst bad.1)

theorem exclusion {V : Type} {f : V → V → G}
    (ρ : V → G) (thin : ∀ x y z, ρ y = ρ z → f x y ≠ star → f x z ≠ star → f x y = f x z)
    (unchanged : ∀ x y, ρ x ≠ ρ y → f x y ≠ star → f x y = Q (ρ x) (ρ y))
    (v : Node → V) : ¬ Rainbow f v := by
  intro rainbow
  let g (i : Fin 3) : Part := fun j => ρ (v (i,j))
  obtain ⟨c,xy,xz,yz⟩ := quotient_exclusion (g 0) (g 1) (g 2)
  obtain ⟨⟨i,a⟩,⟨j,b⟩,lt,eq⟩ := rainbow.every c.castSucc
  change i < j at lt
  have sep : ρ (v (i,a)) ≠ ρ (v (j,b)) :=
    fun he => lt.ne (congrArg Prod.fst (projection ρ thin rainbow he))
  have hs : f (v (i,a)) (v (j,b)) ≠ star := eq ▸ not_star c
  rw [unchanged _ _ sep hs] at eq
  rcases (show i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact xy _ _ eq
  · exact xz _ _ eq
  exact yz _ _ eq

variable {s d : ℕ}

theorem no_rainbow (P : Plan d s) (v : Node → Vertex P) : ¬ Rainbow (colour P) v :=
  exclusion project (fun x y z he hy hz => by rw [narrow x y hy,narrow x z hz,he])
    original v

noncomputable def number (P : Plan d s) : Vertex P ≃ Fin (12*d+1) :=
  Fintype.equivFinOfCardEq (size_vertex P)

noncomputable def painted (P : Plan d s) (x y : Fin (12*d+1)) : G :=
  colour P ((number P).symm x) ((number P).symm y)

theorem numbered_balance (P : Plan d s) : Balanced (painted P) d := by
  refine balance_of_total (f:=painted P) (fun x => diagonal P ((number P).symm x)) ?_
  intro x c
  rw [← total P ((number P).symm x) c]
  exact Fintype.sum_equiv (number P).symm _ _ (fun _ => rfl)

theorem collision (P : Plan d s) (v : Fin 3 × Fin 2 → Fin (12*d+1)) :
    ∃ i j k l : Fin 3 × Fin 2, i.1 ≠ j.1 ∧ k.1 ≠ l.1 ∧
      ¬ (i = k ∧ j = l) ∧ ¬ (i = l ∧ j = k) ∧
      painted P (v i) (v j) = painted P (v k) (v l) := by
  by_contra fail
  apply no_rainbow P ((number P).symm ∘ v)
  intro i j k l ij kl he
  by_cases a : i = k ∧ j = l
  · exact Or.inl a
  right
  by_contra b
  exact fail ⟨i,j,k,l,ij,kl,a,b,he⟩

end TwosEven

/-!
# Necessary size and parity

The two elementary counting identities here allow an arbitrary
positive number of colours.
-/

namespace TwosEven
open Finset
set_option autoImplicit false

variable {m n d : ℕ}

theorem reversal_even (E : Finset (Oriented n)) (free : ∀ e ∈ E, e.1 ≠ e.2)
    (rev : ∀ e ∈ E, e.swap ∈ E) : Even #E := by
  let A := E.filter (fun x => x.1 < x.2)
  have sub : A ⊆ up n := fun _ h => (mem_up _).mpr (mem_filter.mp h).2
  have part : E = A ∪ back A := by
    ext x
    rw [mem_union,mem_back]
    constructor
    · intro hx
      rcases lt_or_gt_of_ne (free x hx) with lt|gt
      · exact Or.inl (mem_filter.mpr ⟨hx,lt⟩)
      exact Or.inr (mem_filter.mpr ⟨rev _ hx,gt⟩)
    rintro (ha|hb)
    · exact (mem_filter.mp ha).1
    exact rev _ (mem_filter.mp hb).1
  refine ⟨#A,?_⟩
  rw [part,card_union_of_disjoint (back_disjoint sub),back_card]

theorem handshake {α : Type} [DecidableEq α] (f : Fin n → Fin n → α) (c : α)
    (sym : ∀ x y, f x y = f y x) (deg : ∀ x, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) :
    Even (n*d) := by
  let E := univ.filter (fun e : Oriented n => e.2 ≠ e.1 ∧ f e.1 e.2 = c)
  have size : #E = n*d := by
    unfold E
    rw [card_filter,Fintype.sum_prod_type]
    have row : ∀ x, (∑ y, if y ≠ x ∧ f x y = c then (1:ℕ) else 0) = d := by
      intro x
      rw [← card_filter]
      exact deg _
    simp only [row,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [← size]
  apply reversal_even
  · intro e he
    exact Ne.symm (mem_filter.mp he).2.1
  intro e he
  obtain ⟨ne,hc⟩ := (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_univ _,Ne.symm ne,(sym _ _).trans hc⟩

theorem size_necessary (positive : 0 < n) (f : Fin n → Fin n → Fin m)
    (deg : ∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) :
    n = m*d+1 := by
  let x : Fin n := ⟨0,positive⟩
  let S := univ.filter (fun y => y ≠ x)
  have sum := sum_card_fiberwise_eq_card_filter S univ (f x)
  have each : ∀ c, #(S.filter fun y => f x y = c) = d := by
    intro c
    unfold S
    rw [filter_filter]
    exact deg _ _
  have size : #S + 1 = n := by
    have := card_filter_add_card_filter_not (s:=univ) (fun y => y = x)
    have eq : univ.filter (fun y => y = x) = {x} := by ext y;simp
    rw [eq] at this
    simpa [S,add_comm] using this
  have hh : m*d = #S := by simpa [each] using sum
  omega

theorem parity_necessary (positive : 0 < n) (colours : 0 < m) (parity : Even m)
    (f : Fin n → Fin n → Fin m) (sym : ∀ x y, f x y = f y x)
    (deg : ∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) :
    Even d := by
  have size := size_necessary positive f deg
  obtain ⟨a,ma⟩ := parity
  obtain ⟨k,hk⟩ := handshake f ⟨0,colours⟩ sym (fun x => deg x _)
  have eq : n*d = a*d*d+a*d*d+d := by rw [size,ma];ring
  exact ⟨k-a*d*d,by omega⟩

end TwosEven

/-!
# All sufficiently large admissible orders
-/

namespace TwosEven
open Finset
set_option autoImplicit false

theorem with_capacity (d s : ℕ) (parity : Even d) (capacity : 11*s ≤ d+1)
    (room : d ≤ s*(s-1)) :
    ∃ f : Fin (12*d+1) → Fin (12*d+1) → Fin 12,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ v : Fin 3 × Fin 2 → Fin (12*d+1), Function.Injective v →
        ∃ i j k l : Fin 3 × Fin 2, i.1 ≠ j.1 ∧ k.1 ≠ l.1 ∧
          ¬ (i = k ∧ j = l) ∧ ¬ (i = l ∧ j = k) ∧
          f (v i) (v j) = f (v k) (v l)) := by
  obtain ⟨P⟩ := exists_plan parity capacity room
  exact ⟨painted P,fun _ _ => symmetric P _ _,numbered_balance P,fun v _ => collision P v⟩

theorem every_even_degree (d : ℕ) (large : 142 ≤ d) (parity : Even d) :
    ∃ f : Fin (12*d+1) → Fin (12*d+1) → Fin 12,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ v : Fin 3 × Fin 2 → Fin (12*d+1), Function.Injective v →
        ∃ i j k l : Fin 3 × Fin 2, i.1 ≠ j.1 ∧ k.1 ≠ l.1 ∧
          ¬ (i = k ∧ j = l) ∧ ¬ (i = l ∧ j = k) ∧
          f (v i) (v j) = f (v k) (v l)) := by
  obtain ⟨P⟩ := plan_large large parity
  exact ⟨painted P,fun _ _ => symmetric P _ _,numbered_balance P,fun v _ => collision P v⟩

/-- Beyond the given threshold, the only restriction on the order
is the necessary congruence for a balanced twelve-colouring itself. -/
theorem admissible_orders (n : ℕ) (large : 1705 ≤ n) :
    (∃ (d : ℕ) (f : Fin n → Fin n → Fin 12),
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ v : Fin 3 × Fin 2 → Fin n, Function.Injective v →
        ∃ i j k l : Fin 3 × Fin 2, i.1 ≠ j.1 ∧ k.1 ≠ l.1 ∧
          ¬ (i = k ∧ j = l) ∧ ¬ (i = l ∧ j = k) ∧
          f (v i) (v j) = f (v k) (v l))) ↔ n % 24 = 1 := by
  constructor
  · rintro ⟨d,f,sym,deg,_⟩
    have size := size_necessary (by omega) f deg
    obtain ⟨k,hk⟩ := parity_necessary (by omega) (by decide) ⟨6,rfl⟩ f sym deg
    omega
  intro valid
  let d := 2*(n/24)
  have size : n = 12*d+1 := by unfold d;omega
  have hd : 142 ≤ d := by omega
  have even : Even d := ⟨n/24,by unfold d;omega⟩
  have exist := every_even_degree d hd even
  rw [← size] at exist
  exact ⟨d,exist⟩

end TwosEven

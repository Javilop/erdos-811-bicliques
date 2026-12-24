import TwosEven

/-!
Signatures for the auxiliary graph construction, the degree counts
and both directions of the order criterion.
-/

namespace EvenCheck
open TwosEven Finset
set_option autoImplicit false

variable {n d s m : ℕ}

theorem arithmetic (t d : ℕ) (positive : 0 < t) (large : t*(t+2) ≤ d+1) :
    t*((d+1)/t) ≤ d+1 ∧ d ≤ ((d+1)/t)*((d+1)/t-1) :=
  sufficient_capacity t d positive large

theorem construct (parity : Even d) (capacity : 11*s ≤ d+1)
    (room : d ≤ s*(s-1)) : Nonempty (Plan d s) :=
  exists_plan parity capacity room

theorem threshold (large : 142 ≤ d) (parity : Even d) :
    Nonempty (Plan d ((d+1)/11)) :=
  plan_large large parity

theorem vertices (P : Plan d s) : Fintype.card (Vertex P) = 12*d+1 :=
  size_vertex P

theorem localCount (P : Plan d s) (x : Hub d s) : #(partners P x) = #(hits P x) :=
  partners_card P x

theorem noLoops (P : Plan d s) (x : Hub d s) : x ∉ partners P x :=
  loopless P x

theorem symmetry (P : Plan d s) (x y : Vertex P) : colour P x y = colour P y x :=
  symmetric P x y

theorem degrees (P : Plan d s) (x : Vertex P) (c : Fin 12) :
    #(univ.filter fun y => y ≠ x ∧ colour P x y = c) = d :=
  balanced P x c

theorem omitted (P : Plan d s) (v : Twos.Node → Vertex P) : ¬ Twos.Rainbow (colour P) v :=
  no_rainbow P v

theorem orderNecessary (pos : 0 < n) (f : Fin n → Fin n → Fin m)
    (degree : ∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) : n = m*d+1 :=
  size_necessary pos f degree

theorem parityNecessary (pos : 0 < n) (nonzero : 0 < m) (parity : Even m)
    (f : Fin n → Fin n → Fin m) (sym : ∀ x y, f x y = f y x)
    (degree : ∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) : Even d :=
  parity_necessary pos nonzero parity f sym degree

theorem evenDegree (d : ℕ) (large : 142 ≤ d) (parity : Even d) :
    ∃ f : Fin (12*d+1) → Fin (12*d+1) → Fin 12,
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ v : Fin 3 × Fin 2 → Fin (12*d+1), Function.Injective v →
        ∃ i j k l : Fin 3 × Fin 2, i.1 ≠ j.1 ∧ k.1 ≠ l.1 ∧
          ¬ (i = k ∧ j = l) ∧ ¬ (i = l ∧ j = k) ∧
          f (v i) (v j) = f (v k) (v l)) :=
  every_even_degree d large parity

theorem criterion (n : ℕ) (large : 1705 ≤ n) :
    (∃ (d : ℕ) (f : Fin n → Fin n → Fin 12),
      (∀ x y, f x y = f y x) ∧
      (∀ x c, #(univ.filter fun y => y ≠ x ∧ f x y = c) = d) ∧
      (∀ v : Fin 3 × Fin 2 → Fin n, Function.Injective v →
        ∃ i j k l : Fin 3 × Fin 2, i.1 ≠ j.1 ∧ k.1 ≠ l.1 ∧
          ¬ (i = k ∧ j = l) ∧ ¬ (i = l ∧ j = k) ∧
          f (v i) (v j) = f (v k) (v l))) ↔ n % 24 = 1 :=
  admissible_orders n large

end EvenCheck

#print axioms TwosEven.sufficient_capacity
#print axioms TwosEven.mem_up
#print axioms TwosEven.mem_back
#print axioms TwosEven.back_card
#print axioms TwosEven.back_disjoint
#print axioms TwosEven.up_card
#print axioms TwosEven.exists_plan
#print axioms TwosEven.plan_large
#print axioms TwosEven.size_hub
#print axioms TwosEven.size_vertex
#print axioms TwosEven.endpoints
#print axioms TwosEven.at_gate
#print axioms TwosEven.partners_card
#print axioms TwosEven.reciprocal
#print axioms TwosEven.same_tag
#print axioms TwosEven.loopless
#print axioms TwosEven.internal_symm
#print axioms TwosEven.symmetric
#print axioms TwosEven.diagonal
#print axioms TwosEven.narrow
#print axioms TwosEven.original
#print axioms TwosEven.sum_outer
#print axioms TwosEven.bridge_outer
#print axioms TwosEven.bridge_delta
#print axioms TwosEven.bridge_hub
#print axioms TwosEven.internal_delta
#print axioms TwosEven.within_hub
#print axioms TwosEven.total
#print axioms TwosEven.balanced
#print axioms TwosEven.projection
#print axioms TwosEven.exclusion
#print axioms TwosEven.no_rainbow
#print axioms TwosEven.numbered_balance
#print axioms TwosEven.collision
#print axioms TwosEven.reversal_even
#print axioms TwosEven.handshake
#print axioms TwosEven.size_necessary
#print axioms TwosEven.parity_necessary
#print axioms TwosEven.with_capacity
#print axioms TwosEven.every_even_degree
#print axioms TwosEven.admissible_orders

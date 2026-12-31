import Context

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Set
open scoped BigOperators
namespace Czedli
variable {X A B : Type*}

def fiber (p : X → A) (a : A) : Set X := {x | p x = a}
def meetFiber (p : X → A) (q : X → B) (a : A) (b : B) : Set X :=
  {x | p x = a ∧ q x = b}
def overlap (p : X → A) (q : X → B) (a : A) (b : B) : Prop :=
  ∃ x : X, p x = a ∧ q x = b

def FiberUniform [Fintype X] (p : X → A) : Prop :=
  ∀ a a' : A, cardSet (fiber p a) = cardSet (fiber p a')

def PairUniform [Fintype X] (p : X → A) (q : X → B) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ a b, overlap p q a b → cardSet (meetFiber p q a b) = k

theorem overlap_subdirect (p : X → A) (q : X → B)
    (hp : Function.Surjective p) (hq : Function.Surjective q) :
    RelSubdirect (overlap p q) := by
  constructor
  · intro a
    obtain ⟨x,hx⟩ := hp a
    exact ⟨q x,x,hx,rfl⟩
  · intro b
    obtain ⟨x,hx⟩ := hq b
    exact ⟨p x,x,rfl,hx⟩

/-- Partition a p-fiber by q-values, all nonempty intersections of
fixed size k. This proves the degree/class-size relation without
assuming either projection has trivial kernel intersection. -/
theorem card_fiber_eq_degree_mul [Fintype X] [Fintype B]
    (p : X → A) (q : X → B) (k : ℕ)
    (hk : ∀ a b, overlap p q a b → cardSet (meetFiber p q a b) = k)
    (a : A) : cardSet (fiber p a) = cardSet {b : B | overlap p q a b} * k := by
  classical
  have hmaps : (fs (fiber p a) : Set X).MapsTo q (fs {b : B | overlap p q a b} : Set B) := by
    intro x hx
    have hx' : p x = a := (mem_fs (S:=fiber p a) (x:=x)).mp hx
    exact (mem_fs (S:={b : B | overlap p q a b}) (x:=q x)).mpr ⟨x,hx',rfl⟩
  have hh := Finset.card_eq_sum_card_fiberwise hmaps
  calc
    cardSet (fiber p a) = ∑ b ∈ fs {b : B | overlap p q a b}, ((fs (fiber p a)).filter (fun x => q x = b)).card := hh
    _ = ∑ b ∈ fs {b : B | overlap p q a b}, k := by
      apply Finset.sum_congr rfl
      intro b hb
      have he : (fs (fiber p a)).filter (fun x => q x = b) = fs (meetFiber p q a b) := by
        ext x
        simp [fiber,meetFiber]
      rw [he]
      exact hk a b ((mem_fs (S:={b : B | overlap p q a b}) (x:=b)).mp hb)
    _ = cardSet {b : B | overlap p q a b} * k := by simp [cardSet]

lemma overlap_swap (p : X → A) (q : X → B) (a : A) (b : B) :
    overlap q p b a ↔ overlap p q a b := by
  unfold overlap
  simp [and_comm]

lemma meetFiber_swap (p : X → A) (q : X → B) (a : A) (b : B) :
    meetFiber q p b a = meetFiber p q a b := by
  ext x
  simp [meetFiber,and_comm]

theorem overlap_uniform [Fintype X] [Fintype A] [Fintype B]
    (p : X → A) (q : X → B)
    (hp : FiberUniform p) (hq : FiberUniform q) (hpair : PairUniform p q) :
    RelUniform (overlap p q) := by
  obtain ⟨k,hk,hk'⟩ := hpair
  have hswap : ∀ b a, overlap q p b a → cardSet (meetFiber q p b a) = k := by
    intro b a h
    rw [meetFiber_swap]
    exact hk' a b ((overlap_swap p q a b).mp h)
  constructor
  · intro a a'
    apply Nat.eq_of_mul_eq_mul_right hk
    rw [←card_fiber_eq_degree_mul p q k hk' a,←card_fiber_eq_degree_mul p q k hk' a']
    exact hp a a'
  · intro b b'
    have h1 := card_fiber_eq_degree_mul q p k hswap b
    have h2 := card_fiber_eq_degree_mul q p k hswap b'
    have he (b : B) : {a : A | overlap q p b a} = {a : A | overlap p q a b} := by
      ext a; exact overlap_swap p q a b
    rw [he b] at h1
    rw [he b'] at h2
    apply Nat.eq_of_mul_eq_mul_right hk
    rw [←h1,←h2]
    exact hq b b'

#print axioms overlap_uniform
#print axioms card_fiber_eq_degree_mul
end Czedli

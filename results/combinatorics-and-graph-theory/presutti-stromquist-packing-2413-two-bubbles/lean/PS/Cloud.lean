import PS.Inflate

/-! Finite quadrature. We keep the indices so each isolated rectangle
can subsequently be inflated. -/

open Finset
noncomputable section
namespace PS

structure Cloud (α : Type) where
  I : Type
  fin : Fintype I
  w : I → ℝ
  nonneg : ∀ i, 0 ≤ w i
  pos : I → α

attribute [instance] Cloud.fin
namespace Cloud
variable {α β : Type}

def empty : Cloud α := ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim⟩

def atom (x : α) (w : ℝ) (h : 0 ≤ w) : Cloud α :=
  ⟨Unit, inferInstance, fun _ => w, fun _ => h, fun _ => x⟩

def join (A B : Cloud α) : Cloud α :=
  ⟨A.I ⊕ B.I, inferInstance, Sum.elim A.w B.w, by
    rintro (i|j)
    exact A.nonneg i
    exact B.nonneg j, Sum.elim A.pos B.pos⟩

def map (A : Cloud α) (f : α → β) : Cloud β := ⟨A.I, A.fin, A.w, A.nonneg, f ∘ A.pos⟩

def mass (A : Cloud α) := ∑ i, A.w i
def fourth (A : Cloud α) := ∑ i, (A.w i)^4
def E (A : Cloud α) (f : A.I → ℝ) := ∑ i, A.w i * f i
def avg (A : Cloud α) (f : α → ℝ) := A.E (fun i => f (A.pos i))
def Simple (A : Cloud α) := Function.Injective A.pos
def Apart (A B : Cloud α) := ∀ i j, A.pos i ≠ B.pos j

@[simp] lemma mass_empty : (empty : Cloud α).mass = 0 := by simp [mass, empty]
@[simp] lemma fourth_empty : (empty : Cloud α).fourth = 0 := by simp [fourth, empty]
@[simp] lemma avg_empty (f : α → ℝ) : empty.avg f = 0 := by simp [avg, E, empty]
@[simp] lemma mass_atom (x : α) (w h) : (atom x w h).mass = w := by simp [mass, atom]
@[simp] lemma fourth_atom (x : α) (w h) : (atom x w h).fourth = w^4 := by simp [fourth, atom]
@[simp] lemma avg_atom (x : α) (w h) (f) : (atom x w h).avg f = w * f x := by
  simp [avg, E, atom]

variable (A B : Cloud α) (C : Cloud β)

@[simp] lemma mass_join : (A.join B).mass = A.mass + B.mass := by
  unfold mass join
  rw [Fintype.sum_sum_type]
  rfl
@[simp] lemma fourth_join : (A.join B).fourth = A.fourth + B.fourth := by
  unfold fourth join
  rw [Fintype.sum_sum_type]
  rfl
@[simp] lemma avg_join (f) : (A.join B).avg f = A.avg f + B.avg f := by
  unfold avg E join
  rw [Fintype.sum_sum_type]
  rfl
@[simp] lemma mass_map (f : α → β) : (A.map f).mass = A.mass := rfl
@[simp] lemma fourth_map (f : α → β) : (A.map f).fourth = A.fourth := rfl
@[simp] lemma avg_map (f : α → β) (g) : (A.map f).avg g = A.avg (fun x => g (f x)) := rfl

lemma simple_join (ha : A.Simple) (hb : B.Simple) (hab : A.Apart B) : (A.join B).Simple := by
  rintro (i|j) (k|l) h
  · exact congrArg Sum.inl (ha h)
  · exact (hab i l h).elim
  · exact (hab k j (Eq.symm h)).elim
  · exact congrArg Sum.inr (hb h)

lemma simple_map (f : α → β) (ha : A.Simple) (hf : Function.Injective f) :
    (A.map f).Simple := hf.comp ha

lemma E_add (f g : A.I → ℝ) : A.E (fun i => f i + g i) = A.E f + A.E g := by
  simp [E, mul_add, sum_add_distrib]
lemma E_const (r : ℝ) : A.E (fun _ => r) = A.mass * r := (sum_mul ..).symm
lemma E_mul (r : ℝ) (f : A.I → ℝ) : A.E (fun i => f i * r) = A.E f * r := by
  simp only [E, sum_mul, mul_assoc]
lemma mul_E (r : ℝ) (f : A.I → ℝ) : A.E (fun i => r * f i) = r * A.E f := by
  simp only [E, mul_sum, mul_left_comm r]
lemma E_swap (f : A.I → C.I → ℝ) :
    A.E (fun i => C.E (f i)) = C.E (fun j => A.E (fun i => f i j)) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring
lemma avg_add (f g : α → ℝ) : A.avg (fun t => f t + g t) = A.avg f + A.avg g := by
  simp [avg, E_add]
lemma avg_const (r : ℝ) : A.avg (fun _ => r) = A.mass * r := A.E_const r
lemma avg_mul (r : ℝ) (f : α → ℝ) : A.avg (fun t => f t * r) = A.avg f * r := by
  simp only [avg, E_mul]
lemma mul_avg (r : ℝ) (f : α → ℝ) : A.avg (fun t => r * f t) = r * A.avg f := by
  simp only [avg, mul_E]
lemma swap (f : α → β → ℝ) :
    A.avg (fun i => C.avg (f i)) = C.avg (fun j => A.avg (fun i => f i j)) :=
  E_swap _ _ (fun i j => f (A.pos i) (C.pos j))

end Cloud

abbrev Line := Cloud ℝ
def Before (A B : Line) := ∀ i j, A.pos i < B.pos j

def two (A B : Line) := A.avg fun i => B.avg fun j => if i < j then 1 else 0
def three (A B C : Line) := A.avg fun i => B.avg fun j => C.avg fun k =>
  if i < j ∧ j < k then 1 else 0
def four (A B C D : Line) := A.avg fun i => B.avg fun j => C.avg fun k => D.avg fun l =>
  if i < j ∧ j < k ∧ k < l then 1 else 0

end PS

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
open Set Function MeasureTheory Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace BF
noncomputable section

abbrev X (m : ℕ) := Fin m → ℝ
abbrev Z (d : ℕ) := X d × ℝ
abbrev H (m d : ℕ) := X m × X d
abbrev Space (m d : ℕ) := H m d × ℝ

def Body {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] (K : Set E) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

def Feasible {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) (p : E) (β : ℝ) : Prop :=
  0≤β ∧ ∀ x∈K,(1+β) • p-β • x∈K

def symAt {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) (p : E) : ℝ :=
  sSup {β : ℝ | Feasible K p β}

def sym {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) : ℝ :=
  sSup {β : ℝ | ∃ p∈K,Feasible K p β}

def ExactUnique {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) (α : ℝ) : Prop :=
  (0:E)∈K ∧ Feasible K 0 α ∧
  (∀ p∈K,∀ β,Feasible K p β → β≤α) ∧
  (∀ p∈K,Feasible K p α → p=0)

theorem sym_exact {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} {α : ℝ}
    (h : ExactUnique K α) : sym K=α ∧ symAt K 0=α := by
  have hh : α∈{β : ℝ | ∃ p∈K,Feasible K p β} := ⟨0,h.1,h.2.1⟩
  have hsup : ∀ b∈{β : ℝ | ∃ p∈K,Feasible K p β},b≤α := by
    rintro b ⟨p,hp,hb⟩
    exact h.2.2.1 p hp b hb
  have hAt : α∈{β : ℝ | Feasible K 0 β} := h.2.1
  have hAtup : ∀ b∈{β : ℝ | Feasible K 0 β},b≤α := fun b hb=>h.2.2.1 0 h.1 b hb
  exact ⟨le_antisymm (csSup_le ⟨α,hh⟩ hsup) (le_csSup ⟨α,hsup⟩ hh),
    le_antisymm (csSup_le ⟨α,hAt⟩ hAtup) (le_csSup ⟨α,hAtup⟩ hAt)⟩

-- A bounded polyhedron represented by finitely many linear inequalities
-- (with constant 1, as all bodies constructed here contain zero in the interior).
def Polytope {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] (K : Set E) : Prop :=
  IsCompact K ∧ ∃ F : Finset (E→ₗ[ℝ]ℝ),K={x | ∀ f∈F,f x≤1}

-- Exact coordinate rationality of the affine inequalities (the coordinate unit vectors).
def unitX (m d : ℕ) (i : Fin m) : Space m d := ((fun j=>if j=i then 1 else 0,0),0)
def unitY (m d : ℕ) (i : Fin d) : Space m d := ((0,fun j=>if j=i then 1 else 0),0)
def unitS (m d : ℕ) : Space m d := ((0,0),1)

def RatReal (x : ℝ) : Prop := ∃ r : ℚ,(r:ℝ)=x

def RationalForm {m d : ℕ} (f : Space m d→ₗ[ℝ]ℝ) : Prop :=
  (∀ i : Fin m,RatReal (f (unitX m d i))) ∧
  (∀ i : Fin d,RatReal (f (unitY m d i))) ∧ RatReal (f (unitS m d))

def RationalPolytope {m d : ℕ} (K : Set (Space m d)) : Prop :=
  IsCompact K ∧ ∃ F : Finset (Space m d→ₗ[ℝ]ℝ),
    K={x | ∀ f∈F,f x≤1} ∧ ∀ f∈F,RationalForm f

theorem rat_zero : RatReal (0:ℝ) := ⟨0,by norm_num⟩
theorem rat_one : RatReal (1:ℝ) := ⟨1,by norm_num⟩
theorem rat_add {a b : ℝ} (ha : RatReal a) (hb : RatReal b) : RatReal (a+b) := by
  obtain ⟨r,rfl⟩ := ha; obtain ⟨s,rfl⟩ := hb
  exact ⟨r+s,by norm_cast⟩
theorem rat_neg {a : ℝ} (ha : RatReal a) : RatReal (-a) := by
  obtain ⟨r,rfl⟩ := ha; exact ⟨-r,by norm_cast⟩
theorem rat_sub {a b : ℝ} (ha : RatReal a) (hb : RatReal b) : RatReal (a-b) :=
  by simpa [sub_eq_add_neg] using rat_add ha (rat_neg hb)
theorem rat_mul {a b : ℝ} (ha : RatReal a) (hb : RatReal b) : RatReal (a*b) := by
  obtain ⟨r,rfl⟩ := ha; obtain ⟨s,rfl⟩ := hb; exact ⟨r*s,by norm_cast⟩
theorem rat_inv {a : ℝ} (ha : RatReal a) : RatReal (a⁻¹) := by
  obtain ⟨r,rfl⟩ := ha; exact ⟨r⁻¹,by norm_cast⟩
theorem rat_div {a b : ℝ} (ha : RatReal a) (hb : RatReal b) : RatReal (a/b) :=
  by simpa [div_eq_mul_inv] using rat_mul ha (rat_inv hb)
theorem rat_sum {ι : Type*} (F : Finset ι) (f : ι→ℝ) (hf : ∀ i∈F,RatReal (f i)) :
    RatReal (∑ i∈F,f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact rat_zero
  | insert i F hi ih =>
    rw [Finset.sum_insert hi]
    exact rat_add (hf i (Finset.mem_insert_self _ _)) (ih fun j hj=>hf j (Finset.mem_insert_of_mem hj))

-- Exact finite maximum of actual linear rows. Including a zero row makes it nonnegative.
def rowMax {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    (F : ι→(E→ₗ[ℝ]ℝ)) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i=>F i x)

theorem rowMax_le_iff {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    (F : ι→(E→ₗ[ℝ]ℝ)) (x : E) (t : ℝ) : rowMax F x≤t ↔ ∀ i,F i x≤t := by
  unfold rowMax
  simp [Finset.sup'_le_iff]

theorem row_le_max {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    (F : ι→(E→ₗ[ℝ]ℝ)) (x : E) (i : ι) : F i x≤rowMax F x :=
  (rowMax_le_iff F x _).mp le_rfl i

theorem row_max_attains {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    (F : ι→(E→ₗ[ℝ]ℝ)) (x : E) : ∃ i,rowMax F x=F i x := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i=>F i x)
  exact ⟨i,he⟩

theorem rowMax_zero {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    (F : ι→(E→ₗ[ℝ]ℝ)) : rowMax F 0=0 := by
  obtain ⟨i,hi⟩ := row_max_attains F 0
  rw [hi,map_zero]

theorem rowMax_nonneg {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    (F : ι→(E→ₗ[ℝ]ℝ)) (i0 : ι) (hi : F i0=0) (x : E) : 0≤rowMax F x := by
  simpa [hi] using row_le_max F x i0

theorem rowMax_smul {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    (F : ι→(E→ₗ[ℝ]ℝ)) {c : ℝ} (hc : 0≤c) (x : E) :
    rowMax F (c • x)=c*rowMax F x := by
  apply le_antisymm
  · apply (rowMax_le_iff F _ _).mpr
    intro i
    rw [map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (row_le_max F x i) hc
  · obtain ⟨i,hi⟩ := row_max_attains F x
    rw [hi,←smul_eq_mul,←map_smul]
    exact row_le_max F _ i

theorem rowMax_cont {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [Nonempty ι] (F : ι→(E→ₗ[ℝ]ℝ)) : Continuous (rowMax F) := by
  unfold rowMax
  exact Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _=>(F i).continuous_of_finiteDimensional)

theorem rowMax_combo {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    (F : ι→(E→ₗ[ℝ]ℝ)) (u v : E) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    rowMax F (a • u+b • v)≤a*rowMax F u+b*rowMax F v := by
  apply (rowMax_le_iff F _ _).mpr
  intro i
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (row_le_max F u i) ha)
    (mul_le_mul_of_nonneg_left (row_le_max F v i) hb)

#print axioms rowMax_smul
end
end BF

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace CFR
abbrev Ω₀ := ℕ → ℝ
def μ₀ : Measure Ω₀ := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
instance : IsProbabilityMeasure μ₀ := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)))
def coords (i : ℕ) (ω : Ω₀) := ω i
lemma coords_meas (i:ℕ) : Measurable (coords i) := measurable_pi_apply i
lemma coords_law (i:ℕ) : μ₀.map (coords i)=gaussianReal 0 1 :=
  Measure.infinitePi_map_eval _ i
lemma coords_indep : iIndepFun coords μ₀ :=
  iIndepFun_infinitePi (P:=fun _ : ℕ => gaussianReal 0 1) (X:=fun _ x=>x) (fun _=>measurable_id)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (X : ℕ → Ω → ℝ)
def S (k:ℕ) (ω:Ω) : ℝ := ∑ i∈Finset.range k,X i ω
def B (a b:ℕ) (ω:Ω) : ℝ := ∑ i∈Finset.Ico a b,X i ω
lemma S_meas (hm:∀ i,Measurable (X i)) (k:ℕ) : Measurable (S X k) :=
  Finset.measurable_fun_sum _ (fun i _=>hm i)
lemma B_meas (hm:∀ i,Measurable (X i)) (a b:ℕ) : Measurable (B X a b) :=
  Finset.measurable_fun_sum _ (fun i _=>hm i)
@[simp] lemma S_zero (ω:Ω) : S X 0 ω=0 := by simp [S]
lemma S_add_B (a b:ℕ) (h:a≤b) (ω:Ω) : S X a ω+B X a b ω=S X b ω := by
  unfold S B
  exact Finset.sum_range_add_sum_Ico _ h
lemma sum_gauss (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (hl:∀ i,μ.map (X i)=gaussianReal 0 1) (s:Finset ℕ) :
    μ.map (∑ i∈s,X i)=gaussianReal 0 (s.card:ℝ≥0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [gaussianReal_zero_var]
    change μ.map (fun _ : Ω => (0:ℝ))=Measure.dirac 0
    simp [Measure.map_const]
  | @insert i s h ih =>
    rw [Finset.sum_insert h,add_comm]
    have H := gaussianReal_add_gaussianReal_of_indepFun
      (hi.indepFun_finsetSum_of_notMem hm h) ih (hl i)
    simpa [Finset.card_insert_of_notMem h,Nat.cast_succ] using H
lemma S_law (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (hl:∀ i,μ.map (X i)=gaussianReal 0 1) (k:ℕ) :
    μ.map (S X k)=gaussianReal 0 (k:ℝ≥0) := by
  have E : S X k = ∑ i∈Finset.range k,X i := by ext ω; simp [S,Finset.sum_apply]
  rw [E,sum_gauss X hm hi hl,Finset.card_range]
lemma B_law (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (hl:∀ i,μ.map (X i)=gaussianReal 0 1) (a b:ℕ) :
    μ.map (B X a b)=gaussianReal 0 ((b-a:ℕ):ℝ≥0) := by
  have E : B X a b = ∑ i∈Finset.Ico a b,X i := by ext ω; simp [B,Finset.sum_apply]
  rw [E,sum_gauss X hm hi hl,Nat.card_Ico]
end CFR

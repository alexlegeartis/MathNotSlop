import Base
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped ENNReal BigOperators
open Set MeasureTheory Function
namespace CoverHart
noncomputable section

def ProbVec {X : Type*} [Fintype X] (p : X→ℝ) : Prop :=
  (∀i,0≤p i) ∧ ∑i,p i=1

def mean {X : Type*} [Fintype X] (L : Loss X) (p : X→ℝ) (i : X) : ℝ :=
  ∑j,L i j*p j
def quad {X : Type*} [Fintype X] (L : Loss X) (p : X→ℝ) : ℝ :=
  ∑i,p i * mean L p i

def FiniteCH {X : Type*} [Fintype X] (L : Loss X) : Prop :=
  Nonneg L ∧ DiagonalZero L ∧ ∀p : X→ℝ,ProbVec p→∀i,quad L p≤2*mean L p i

theorem mean_nonneg {X : Type*} [Fintype X] {L : Loss X} (hL : Nonneg L) {p : X→ℝ}
    (hp : ∀j,0≤p j) (i : X) : 0≤mean L p i :=
  Finset.sum_nonneg fun j _=>mul_nonneg (hL i j) (hp j)

theorem quad_nonneg {X : Type*} [Fintype X] {L : Loss X} (hL : Nonneg L) {p : X→ℝ}
    (hp : ∀j,0≤p j) : 0≤quad L p :=
  Finset.sum_nonneg fun j _=>mul_nonneg (hp j) (mean_nonneg hL hp j)

def weights {X : Type*} [MeasurableSpace X] (μ : Measure X) (i : X) : ℝ :=
  (μ {i}).toReal

theorem weights_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X) (i : X) : 0≤weights μ i :=
  ENNReal.toReal_nonneg

theorem weight_finite {X : Type*} [MeasurableSpace X] {μ : Measure X} (hμ : μ univ=1) (i : X) :
    μ {i}≠∞ :=
  ((measure_mono (subset_univ _)).trans_lt (by rw [hμ]; exact ENNReal.one_lt_top)).ne

theorem ofReal_weight {X : Type*} [MeasurableSpace X] {μ : Measure X} (hμ : μ univ=1) (i : X) :
    ENNReal.ofReal (weights μ i)=μ {i} := ENNReal.ofReal_toReal (weight_finite hμ i)

theorem weights_prob {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} (hμ : μ univ=1) : ProbVec (weights μ) := by
  refine ⟨weights_nonneg _,?_⟩
  have H := lintegral_fintype (μ:=μ) (fun _ : X=>(1:ℝ≥0∞))
  simp only [lintegral_const,hμ,one_mul] at H
  have H' := ENNReal.ofReal_sum_of_nonneg (s:=Finset.univ) (fun i _=>weights_nonneg μ i)
  rw [show (∑i,ENNReal.ofReal (weights μ i))=∑i,μ ({i}:Set X) from Finset.sum_congr rfl (fun i _=>ofReal_weight hμ i),←H] at H'
  have H'' := congrArg ENNReal.toReal H'
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _=>weights_nonneg μ j),ENNReal.toReal_one] at H''

/-- On a finite Hausdorff space every actual real probability vector
gives a Radon probability. Conversely weights_prob holds for every
probability measure, without any extra restriction. -/
def measureVec {X : Type*} [MeasurableSpace X] (p : X→ℝ) : Measure X :=
  Measure.sum (fun i=>ENNReal.ofReal (p i)•Measure.dirac i)

theorem measureVec_apply_singleton {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : X→ℝ) (i : X) : measureVec p {i}=ENNReal.ofReal (p i) :=
  Measure.sum_smul_dirac_singleton

theorem measureVec_weights {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {p : X→ℝ} (hp : ∀i,0≤p i) :
    weights (measureVec p)=p := by
  funext i; simp [weights,measureVec_apply_singleton,ENNReal.toReal_ofReal (hp i)]

theorem measureVec_radon {X : Type*} [Fintype X] [TopologicalSpace X] [MeasurableSpace X]
    {p : X→ℝ} (hp : ProbVec p) : RadonProb (measureVec p) := by
  refine ⟨?_,⟨fun s _ r hr=>⟨s,Subset.rfl,(Set.toFinite s).isCompact,hr⟩⟩⟩
  rw [measureVec,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one,tsum_fintype]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>hp.1 i),hp.2]
  simp

theorem risk_finite {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {L : Loss X} (hL : Nonneg L) {μ : Measure X} (hμ : μ univ=1) (i : X) :
    Risk L μ i=ENNReal.ofReal (mean L (weights μ) i) := by
  rw [Risk,lintegral_fintype,mean]
  simp_rw [←ofReal_weight hμ]
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (hL i j) (weights_nonneg μ j))]
  simp_rw [ENNReal.ofReal_mul (hL i _)]

theorem beta_finite {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {L : Loss X} (hL : Nonneg L) {μ : Measure X} (hμ : μ univ=1) :
    Beta L μ=ENNReal.ofReal (quad L (weights μ)) := by
  rw [Beta,lintegral_fintype,quad]
  simp_rw [risk_finite hL hμ,←ofReal_weight hμ]
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (weights_nonneg μ j) (mean_nonneg hL (weights_nonneg μ) j))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [ENNReal.ofReal_mul (weights_nonneg μ j),mul_comm]

theorem finiteCH_of_actual {X : Type*} [Fintype X] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {L : Loss X} (h : CoverHartClass L) : FiniteCH L := by
  refine ⟨h.1,h.2.1,fun p hp i=>?_⟩
  have H := upper_at h (measureVec_radon hp) i
  rw [beta_finite h.1 (measureVec_radon hp).1,risk_finite h.1 (measureVec_radon hp).1,
    measureVec_weights hp.1,←show ENNReal.ofReal 2=2 from by norm_num,
    ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)] at H
  have H' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rwa [ENNReal.toReal_ofReal (quad_nonneg h.1 hp.1),
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (mean_nonneg h.1 hp.1 i))] at H'

theorem actual_of_finiteCH {X : Type*} [Fintype X] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {L : Loss X} (h : FiniteCH L) : CoverHartClass L := by
  refine ⟨h.1,h.2.1,⟨fun _ _ _=>(Set.toFinite _).measurableSet,fun _ _ _=>(Set.toFinite _).measurableSet⟩,fun μ hμ=>⟨lower_universal L μ hμ.1,?_⟩⟩
  apply upper_from_all
  intro i
  rw [beta_finite h.1 hμ.1,risk_finite h.1 hμ.1,←show ENNReal.ofReal 2=2 from by norm_num,
    ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  exact ENNReal.ofReal_le_ofReal (h.2.2 _ (weights_prob hμ.1) i)

theorem finiteCH_iff_actual {X : Type*} [Fintype X] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (L : Loss X) : FiniteCH L↔CoverHartClass L :=
  ⟨actual_of_finiteCH,finiteCH_of_actual⟩

end
end CoverHart

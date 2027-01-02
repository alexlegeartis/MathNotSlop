import Rotation
import Phase
import AtomLaw
import Mathlib.MeasureTheory.Measure.Support

noncomputable section
open Set Function MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Classical
namespace BCD

def σprob : Measure C := (ENNReal.ofReal (2*Real.pi))⁻¹ • σ

theorem σprob_mass : σprob univ = 1 := by
  rw [σprob,Measure.smul_apply,smul_eq_mul,AddCircle.measure_univ]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

theorem σprob_null (A : Set C) : σprob A=0 ↔ σ A=0 := by
  rw [σprob,Measure.smul_apply,smul_eq_mul,mul_eq_zero]
  exact or_iff_right (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

def C1 (b : C) : Prop := ∀ x : C, x∈Hpos 0 ∨ x∈Hneg 0 ∨ x∈Hpos b ∨ x∈Hneg b
def C2 (b : C) : Prop := DenseRange (fun n : ℤ => n • (b+b))
def statProb (b : C) (p q a d : ℝ≥0) (μ : Measure C) : Prop :=
  μ univ=1 ∧ K b p q a d μ=μ
def full (μ : Measure C) : Prop := ∀ U : Set C, IsOpen U → U.Nonempty → 0<μ U

/-- The established source theorem, Burchard–Chambers–Dranovski v2 (2016),
    Theorem 2 p.4, specialized to the angular model of two opposite pairs of
    directions and four positive weights. The geometric hypotheses are
    expressed as exact semicircle cover and dense translation powers. -/
def FoldingExistence : Prop := ∀ b : C, C1 b → C2 b → ∀ p q a d : ℝ≥0,
    p+q=1 → a+d=1 → 0<p → 0<q → 0<a → 0<d →
    ∃ μ : Measure C, statProb b p q a d μ ∧ full μ ∧
      ∀ ν : Measure C, statProb b p q a d ν → ν=μ

theorem counterexample (existence : FoldingExistence) (dk : DK) (b : C)
    (hb : addOrderOf (b+b)=0) (p q a d : ℝ≥0) (hpq : p+q=1) (had : a+d=1)
    (hp : 0<p) (hq : 0<q) (ha : 0<a) (hd : 0<d) (hpne : p≠q) :
    C1 b ∧ C2 b ∧ ∃ μ : Measure C, statProb b p q a d μ ∧ full μ ∧
      (∀ ν : Measure C, statProb b p q a d ν → ν=μ) ∧
      μ ⟂ₘ σprob ∧ (∀ x : C, μ {x}=0) ∧
      (∃ A : Set C, MeasurableSet A ∧ μ A=0 ∧ σprob A≠0) := by
  have hC1 : C1 b := cover b hb
  have hC2 : C2 b := dense_rotation b hb
  obtain ⟨μ,hμ,hfull,huniq⟩ := existence b hC1 hC2 p q a d hpq had hp hq ha hd
  letI : IsProbabilityMeasure μ := ⟨hμ.1⟩
  obtain ⟨h1,h2⟩ := split_stationary rotation_rigidity b hb p q a d hpq had ha.ne' hd.ne' μ hμ.2
  have hsing := pure_singular b hb p q hpq hp hq hpne μ h1 h2
  have hsing' : μ ⟂ₘ σprob := (hsing.symm.smul _).symm
  have hn := stationary_no_atoms dk b hb p q hpq hp hq μ h1 h2
  refine ⟨hC1,hC2,μ,hμ,hfull,huniq,hsing',hn,?_,?_,?_,?_⟩
  exact hsing'.nullSet
  exact hsing'.measurableSet_nullSet
  exact hsing'.measure_nullSet
  intro hzero
  have hcomp := hsing'.measure_compl_nullSet
  have hle : σprob univ ≤ 0 := calc
    σprob univ = σprob (hsing'.nullSet ∪ hsing'.nullSetᶜ) := by rw [union_compl_self]
    _ ≤ σprob hsing'.nullSet + σprob hsing'.nullSetᶜ := measure_union_le _ _
    _ = 0 := by rw [hzero,hcomp,zero_add]
  rw [σprob_mass] at hle; norm_num at hle

theorem K_scale (b : C) (p q a d : ℝ≥0) (r : ℝ≥0∞) (μ : Measure C) :
    K b p q a d (r • μ)=r • K b p q a d μ := by
  simp only [K,P,Measure.map_smul,smul_add]
  rw [smul_comm p r,smul_comm q r,smul_comm (1/2:ℝ≥0) r,smul_comm (1/2:ℝ≥0) r]
  simp only [← smul_add,smul_comm a r,smul_comm d r]

theorem even_case (existence : FoldingExistence) (b : C) (hb : addOrderOf (b+b)=0)
    (a d : ℝ≥0) (had : a+d=1) (ha : 0<a) (hd : 0<d) :
    statProb b (1/2) (1/2) a d σprob ∧
      ∀ ν : Measure C, statProb b (1/2) (1/2) a d ν → ν=σprob := by
  have hs : statProb b (1/2) (1/2) a d σprob := by
    refine ⟨σprob_mass,?_⟩
    rw [σprob,K_scale,uniform_balanced b a d had]
  obtain ⟨μ,hm,hf,hu⟩ := existence b (cover b hb) (dense_rotation b hb) (1/2) (1/2) a d
    (by norm_num) had (by norm_num) (by norm_num) ha hd
  exact ⟨hs, fun ν hv => (hu ν hv).trans (hu σprob hs).symm⟩

theorem explicit_counterexample (existence : FoldingExistence) (dk : DK) :
    let b : C := ↑(Real.pi * (Real.sqrt 2 - 1))
    C1 b ∧ C2 b ∧ ∃ μ : Measure C, statProb b (2/3) (1/3) (1/2) (1/2) μ ∧ full μ ∧
      (∀ ν : Measure C, statProb b (2/3) (1/3) (1/2) (1/2) ν → ν=μ) ∧
      μ ⟂ₘ σprob ∧ (∀ x : C, μ {x}=0) ∧
      (∃ A : Set C, MeasurableSet A ∧ μ A=0 ∧ σprob A≠0) := by
  exact counterexample existence dk _ explicit_angle (2/3) (1/3) (1/2) (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end BCD

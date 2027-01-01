import Base
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set Filter Finset
open scoped OnePoint Topology ComplexConjugate BigOperators
namespace VN
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Sign or conjugate phase, including zero, for both real and complex scalars. -/
def phase (a : 𝕜) : 𝕜 := if a=0 then 1 else conj a / (↑‖a‖:𝕜)
lemma phase_norm (a : 𝕜) : ‖phase a‖ = 1 := by
  by_cases ha : a=0
  · simp [phase,ha]
  · rw [phase,if_neg ha,norm_div,RCLike.norm_conj,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr ha)]
lemma phase_mul (a : 𝕜) : phase a * a = (↑‖a‖:𝕜) := by
  by_cases ha : a=0
  · simp [phase,ha]
  · have hn : (↑‖a‖:𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha
    rw [phase,if_neg ha,div_mul_eq_mul_div,RCLike.conj_mul]
    field_simp [hn]

lemma prefixMap_eq_sum (u : ℕ → 𝕜) (a : 𝕜) (N : ℕ) :
    prefixMap u a N = (∑ n ∈ range N,u n • spike n)+a • tail N := by
  let f := prefixMap u a N
  have hc : cut N f = f := by
    apply eq_nat
    intro n
    by_cases h : n < N <;> simp [cut,f,h]
  calc
    _ = cut N f := hc.symm
    _ = (∑ n ∈ range N, f (↑n) • spike n)+f ∞ • tail N := cut_eq_sum N f
    _ = _ := by
      rw [show f ∞ = a by rfl]
      congr 1
      apply sum_congr rfl
      intro n hn
      simp only [f,prefix_nat,if_pos (mem_range.mp hn)]

lemma prefixMap_norm_le (u : ℕ → 𝕜) (a : 𝕜) (N : ℕ)
    (hu : ∀ n, n < N → ‖u n‖ ≤ 1) (ha : ‖a‖ ≤ 1) : ‖prefixMap u a N‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro x
  induction x using OnePoint.rec with
  | infty => simpa only [prefix_inf] using ha
  | coe n =>
    rw [prefix_nat]
    by_cases h : n < N
    · simpa only [if_pos h] using hu n h
    · simpa only [if_neg h] using ha

def coeff (μ : Dual 𝕜) (n : ℕ) : 𝕜 := μ (spike n)

lemma coeff_sum_bound (μ : Dual 𝕜) (N : ℕ) :
    ∑ n ∈ range N, ‖coeff μ n‖ ≤ ‖μ‖ := by
  let u := fun n => phase (coeff μ n)
  let f := prefixMap u 0 N
  have hf : ‖f‖ ≤ 1 := prefixMap_norm_le u 0 N (fun n _ => (phase_norm _).le) (by simp)
  have he : μ f = (↑(∑ n ∈ range N,‖coeff μ n‖):𝕜) := by
    rw [show f = prefixMap u 0 N by rfl,prefixMap_eq_sum,zero_smul,add_zero,map_sum]
    simp only [map_smul,smul_eq_mul,u,coeff,phase_mul,map_sum]
  have h := μ.le_opNorm f
  rw [he,RCLike.norm_ofReal,abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)] at h
  exact h.trans (by simpa using mul_le_mul_of_nonneg_left hf (norm_nonneg μ))

lemma coeff_norm_summable (μ : Dual 𝕜) : Summable (fun n => ‖coeff μ n‖) :=
  summable_of_sum_range_le (fun _ => norm_nonneg _) (coeff_sum_bound μ)
lemma coeff_summable (μ : Dual 𝕜) : Summable (coeff μ) :=
  Summable.of_norm_bounded (coeff_norm_summable μ) (fun _ => le_rfl)

/-- Mass at infinity = value on 1 minus the absolutely summable finite masses. -/
def mass (μ : Dual 𝕜) : 𝕜 := μ 1 - ∑' n, coeff μ n

lemma one_eq_spike_tail (N : ℕ) :
    (1:E 𝕜) = (∑ n ∈ range N, spike n)+tail N := by
  have h : cut N (1:E 𝕜) = 1 := by
    apply eq_nat
    intro n
    simp [cut]
  have hc := cut_eq_sum N (1:E 𝕜)
  rw [h] at hc
  simpa only [ContinuousMap.one_apply,one_smul] using hc

lemma mu_tail (μ : Dual 𝕜) (N : ℕ) : μ (tail N) = μ 1 - ∑ n ∈ range N, coeff μ n := by
  have H := congrArg μ (one_eq_spike_tail (𝕜:=𝕜) N)
  rw [map_add,map_sum] at H
  exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact H.symm))
lemma mass_tendsto (μ : Dual 𝕜) : Tendsto (fun n => μ (tail n)) atTop (𝓝 (mass μ)) := by
  simp_rw [mu_tail]
  exact tendsto_const_nhds.sub (coeff_summable μ).hasSum.tendsto_sum_nat
lemma mass_norm (μ : Dual 𝕜) : ‖mass μ‖ ≤ ‖μ‖ := by
  apply le_of_tendsto (mass_tendsto μ).norm
  exact Eventually.of_forall fun n => by simpa [tail_norm] using μ.le_opNorm (tail n)

def massLinear : Dual 𝕜 →ₗ[𝕜] 𝕜 where
  toFun := mass
  map_add' μ ν := by
    apply tendsto_nhds_unique (mass_tendsto (μ+ν))
    simpa only [ContinuousLinearMap.add_apply] using (mass_tendsto μ).add (mass_tendsto ν)
  map_smul' c μ := by
    apply tendsto_nhds_unique (mass_tendsto (c • μ))
    simpa only [ContinuousLinearMap.smul_apply,RingHom.id_apply,smul_eq_mul] using (mass_tendsto μ).const_mul c

def massCLM : Dual 𝕜 →L[𝕜] 𝕜 :=
  massLinear.mkContinuous 1 (by intro μ; change ‖mass μ‖ ≤ 1*‖μ‖; simpa using mass_norm μ)
@[simp] lemma massCLM_apply (μ : Dual 𝕜) : massCLM μ = mass μ := rfl
lemma mass_inf : mass (point (∞:K) : Dual 𝕜) = 1 := by
  apply tendsto_nhds_unique (mass_tendsto _)
  simpa only [point_apply,tail_inf] using (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (1:𝕜)) atTop (𝓝 1))
lemma mass_nat (n : ℕ) : mass (point (↑n) : Dual 𝕜) = 0 := by
  apply tendsto_nhds_unique (mass_tendsto _)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (n+1)] with k hk
  simp [show n < k by omega]

/-- Norm-convergent sum of all finite point evaluations. -/
def atomic (μ : Dual 𝕜) : Dual 𝕜 := ∑' n, coeff μ n • point (↑n)
lemma atomic_summable (μ : Dual 𝕜) : Summable (fun n => coeff μ n • point (↑n) : ℕ → Dual 𝕜) := by
  apply Summable.of_norm_bounded (coeff_norm_summable μ)
  intro n
  simp [norm_smul,point_norm]
lemma atomic_apply (μ : Dual 𝕜) (f : E 𝕜) :
    atomic μ f = ∑' n, coeff μ n * f (↑n) := by
  have h := (ContinuousLinearMap.apply 𝕜 𝕜 f).map_tsum (atomic_summable μ)
  simpa only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,point_apply,smul_eq_mul,atomic] using h

/-- All continuous linear functionals are the finite masses plus a single
mass at infinity. The proof uses actual finite-prefix density, not Riesz
representation as an assumption. -/
lemma atomic_rep (μ : Dual 𝕜) : μ = mass μ • point ∞ + atomic μ := by
  ext f
  have h₁ := (μ.continuous.tendsto f).comp (cut_tendsto f)
  have hs : Summable (fun n : ℕ => coeff μ n * f (↑n)) := by
    apply Summable.of_norm_bounded ((coeff_norm_summable μ).mul_right ‖f‖)
    intro n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
  have h₂ := hs.hasSum.tendsto_sum_nat.add ((mass_tendsto μ).mul_const (f ∞))
  have heq : ∀ N : ℕ, (∑ n ∈ range N, coeff μ n * f (↑n)) + μ (tail N)*f ∞ = μ (cut N f) := by
    intro N
    rw [cut_eq_sum,map_add,map_sum,map_smul,smul_eq_mul]
    congr 1
    · apply sum_congr rfl
      intro n hn
      simp only [coeff,map_smul,smul_eq_mul,mul_comm]
    · ring
  have H := tendsto_nhds_unique h₁ (h₂.congr heq)
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,point_apply,atomic_apply]
  exact H.trans (add_comm _ _)

#print axioms atomic_rep
#print axioms mass_norm
#print axioms coeff_norm_summable
end
end VN

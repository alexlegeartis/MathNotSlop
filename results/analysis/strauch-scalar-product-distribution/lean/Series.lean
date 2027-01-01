import Spline
import Approx
import Mathlib.Topology.UniformSpace.UniformConvergence

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Strauch
noncomputable section

def rect (s K : ℕ) : Finset (Fin s→ℕ) := Fintype.piFinset (fun _ => Finset.range K)
def splTerm {s : ℕ} (a : Fin s→ℕ) (x : ℝ) : ℝ :=
  spline (fun i => a i+1) x / ∏ i, ((a i:ℝ)+1)
def betaProd {s : ℕ} (a : Fin s→ℕ) (z : Fin s→ℝ) : ℝ := ∏ i, betaTerm (a i) (z i)
def betaCut {s : ℕ} (a : Fin s→ℕ) (x : ℝ) (z : Fin s→ℝ) : ℝ :=
  if total s z < x then betaProd a z else 0

theorem denom_pos {s : ℕ} (a : Fin s→ℕ) :
    0 < ∏ i, ((a i:ℝ)+1) := Finset.prod_pos fun i _ => by positivity

theorem betaProd_integrable {s : ℕ} (a : Fin s→ℕ) : Integrable (betaProd a) volume :=
  Integrable.fintype_prod (f := fun i : Fin s => betaTerm (a i)) (μ := fun _ => volume) (fun i => beta_integrable _)
theorem betaProd_meas {s : ℕ} (a : Fin s→ℕ) : Measurable (betaProd a) :=
  Finset.measurable_prod _ fun i _ => (beta_meas (a i)).comp (measurable_pi_apply i)
theorem betaCut_integrable {s : ℕ} (a : Fin s→ℕ) (x : ℝ) : Integrable (betaCut a x) volume := by
  apply (betaProd_integrable a).mono
  · exact (Measurable.ite (measurableSet_lt (total_cont s).measurable measurable_const)
      (betaProd_meas a) measurable_const).aestronglyMeasurable
  · filter_upwards with z
    unfold betaCut; split_ifs <;> simp

theorem betaProd_cube {s : ℕ} (a : Fin s→ℕ) (z : Fin s→ℝ)
    (hz : ∀ i, z i ∈ Ioc (0:ℝ) 1) :
    betaProd a z = poly (fun i => a i+1) z / ∏ i, ((a i:ℝ)+1) := by
  unfold betaProd poly
  simp_rw [betaTerm,indicator_of_mem (hz _)]
  rw [← Finset.prod_div_distrib]

theorem betaProd_out {s : ℕ} (a : Fin s→ℕ) (z : Fin s→ℝ)
    (hz : ¬ ∀ i, z i ∈ Ioc (0:ℝ) 1) : betaProd a z = 0 := by
  push Not at hz
  obtain ⟨i,hi⟩ := hz
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [betaTerm,hi]

theorem betaCut_eq {s : ℕ} (a : Fin s→ℕ) (x : ℝ) :
    betaCut a x = fun z => (cubeCut s x).indicator (poly (fun i => a i+1)) z / ∏ i, ((a i:ℝ)+1) := by
  ext z
  by_cases hx : total s z < x
  · by_cases hz : ∀ i, z i ∈ Ioc (0:ℝ) 1
    · rw [betaCut,if_pos hx,indicator_of_mem (show z ∈ cubeCut s x from ⟨hz,hx⟩),betaProd_cube a z hz]
    · rw [betaCut,if_pos hx,betaProd_out a z hz,indicator_of_notMem (fun h => hz h.1),zero_div]
  · rw [betaCut,if_neg hx,indicator_of_notMem (fun h => hx h.2),zero_div]

theorem term_integral {s : ℕ} (P : DirichletIntegral) (hs : 0 < s) (a : Fin s→ℕ) (x : ℝ) :
    (∫ z, betaCut a x z) = splTerm a x := by
  rw [betaCut_eq,integral_div,integral_indicator (cubeCut_meas s x),spline_exact P hs]
  rfl

theorem term_nonneg {s : ℕ} (P : DirichletIntegral) (hs : 0 < s) (a : Fin s→ℕ) (x : ℝ) :
    0 ≤ splTerm a x := div_nonneg (spline_nonneg P hs _ _) (denom_pos a).le

theorem approx_expansion (s K : ℕ) (x : ℝ) :
    (fun z => if total s z < x then prodApprox s K z else 0) =
      fun z => ∑ a ∈ rect s K, betaCut a x z := by
  ext z
  have heq : prodApprox s K z = ∑ a ∈ rect s K, betaProd a z := by
    unfold prodApprox approxPdf rect betaProd
    exact Finset.prod_univ_sum (fun _ => Finset.range K) (fun i j => betaTerm j (z i))
  by_cases hx : total s z < x <;> simp [hx,betaCut,heq]

theorem approx_eq_rect (P : DirichletIntegral) (s : ℕ) (hs : 0 < s) (K : ℕ) (x : ℝ) :
    gApprox s K x = ∑ a ∈ rect s K, splTerm a x := by
  unfold gApprox
  rw [approx_expansion,integral_finset_sum _ (fun a _ => betaCut_integrable a x)]
  exact Finset.sum_congr rfl fun a _ => term_integral P hs a x

theorem approx_cont (P : DirichletIntegral) (s : ℕ) (hs : 0 < s) (K : ℕ) :
    Continuous (gApprox s K) := by
  have heq : gApprox s K = fun x => ∑ a ∈ rect s K, splTerm a x := funext (approx_eq_rect P s hs K)
  rw [heq]
  apply continuous_finset_sum _ fun a _ => ?_
  exact (spline_cont _).div_const _

theorem rect_cofinal {s : ℕ} (U : Finset (Fin s→ℕ)) : ∃ K : ℕ, U ⊆ rect s K := by
  classical
  let K := (U.sup fun a => Finset.univ.sup a)+1
  refine ⟨K,fun a ha => ?_⟩
  apply Fintype.mem_piFinset.2
  intro i
  apply Finset.mem_range.2
  have hi : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
  have hu : Finset.univ.sup a ≤ U.sup (fun a => Finset.univ.sup a) := Finset.le_sup ha
  exact Nat.lt_succ_of_le (hi.trans hu)

theorem finite_sum_le (P : DirichletIntegral) {s : ℕ} (hs : 0 < s) (x : ℝ)
    (U : Finset (Fin s→ℕ)) : (∑ a ∈ U, splTerm a x) ≤ g s x := by
  obtain ⟨K,hK⟩ := rect_cofinal U
  calc
    _ ≤ ∑ a ∈ rect s K, splTerm a x :=
      Finset.sum_le_sum_of_subset_of_nonneg hK (fun a _ _ => term_nonneg P hs a x)
    _ = gApprox s K x := (approx_eq_rect P s hs K x).symm
    _ ≤ _ := sub_nonneg.mp (approx_uniform s K x).1

theorem series_hasSum (P : DirichletIntegral) {s : ℕ} (hs : 0 < s) (x : ℝ) :
    HasSum (fun a : Fin s→ℕ => splTerm a x) (g s x) := by
  rw [HasSum,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt ((s:ℝ)/ε)
  have hsmall : (s:ℝ)/(K+1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hh := (div_lt_iff₀ hε).mp hK
    nlinarith
  filter_upwards [eventually_ge_atTop (rect s K)] with U hU
  have hupper := finite_sum_le P hs x U
  have hlower : gApprox s K x ≤ ∑ a ∈ U, splTerm a x := by
    rw [approx_eq_rect P s hs K]
    exact Finset.sum_le_sum_of_subset_of_nonneg hU (fun a _ _ => term_nonneg P hs a x)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hupper)]
  linarith [(approx_uniform s K x).2.2]

theorem series_uniform (s : ℕ) : TendstoUniformly (gApprox s) (g s) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt ((s:ℝ)/ε)
  filter_upwards [eventually_ge_atTop K] with N hN x
  have hsmall : (s:ℝ)/(N+1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hh := (div_lt_iff₀ hε).mp hK
    have hh' : (K:ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have h := approx_uniform s N x
  rw [Real.dist_eq]
  have heq : |gApprox s N x - g s x| = g s x - gApprox s N x := by rw [abs_of_nonpos (by linarith [h.1])]; ring
  first | rw [heq]; exact h.2.2.trans_lt hsmall | rw [abs_of_nonneg h.1]; exact h.2.2.trans_lt hsmall

theorem g_cont (P : DirichletIntegral) (s : ℕ) (hs : 0 < s) : Continuous (g s) :=
  (series_uniform s).continuous (Eventually.of_forall (approx_cont P s hs)).frequently

end
end Strauch

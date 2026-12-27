module

public import Weiss.Gaussian
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Deterministic cylindrical Wiener integrals

An isonormal process on a real Hilbert space is a linear isometry into L²
whose scalar laws are centered Gaussian. We construct one from independent
standard normals. Its specialization to L²(time; H) is our white noise.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped InnerProductSpace lp

namespace Weiss
variable {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def gaussCF (v r : ℝ) : ℂ := Complex.exp ((-v * r ^ 2 / 2 : ℝ) : ℂ)

lemma continuous_cf (r : ℝ) :
    Continuous (fun x : Lp ℝ 2 P => charFun (P.map x) r) := by
  rw [continuous_iff_seqContinuous]
  intro u y h
  exact ((tendstoInMeasure_of_tendsto_Lp h).tendstoInDistribution (fun i =>
    (Lp.stronglyMeasurable (u i)).aemeasurable)).tendsto_charFun r

omit [IsProbabilityMeasure P] in
lemma finite_cf {X : ι → Ω → ℝ} (h : ∀ i, StdNormal (X i) P)
    (ind : iIndepFun X P) (x : ι → ℝ) (r : ℝ) (s : Finset ι) :
    charFun (P.map ⇑(∑ i ∈ s, times (h i) (x i))) r =
      gaussCF (∑ i ∈ s, ‖x i‖ ^ 2) r := by
  let Y := fun i ω => x i * X i ω
  have hm : ∀ i, AEMeasurable (Y i) P := fun i =>
    aemeasurable_const.mul (h i).aemeasurable
  have hi : iIndepFun Y P := ind.comp (fun i y => x i * y) (by fun_prop)
  have ha : ⇑(∑ i ∈ s, times (h i) (x i)) =ᵐ[P] fun ω => ∑ i ∈ s, Y i ω := by
    refine (Lp.coeFn_finsetSum s (fun i => times (h i) (x i))).trans ?_
    have ht : ∀ᵐ ω ∂P, ∀ i ∈ s, times (h i) (x i) ω = X i ω • x i :=
      (ae_ball_iff s.countable_toSet).mpr (fun i _ => times_ae (h i) (x i))
    filter_upwards [ht] with ω hω
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (hω i hi).trans (mul_comm _ _)
  rw [Measure.map_congr ha, (hi.restrict s).charFun_map_fun_finsetSum_eq_prod
    (fun i _ => hm i), Finset.prod_apply, gaussCF, ← Finset.sum_neg_distrib,
    Finset.sum_mul, Finset.sum_div, Complex.ofReal_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  dsimp [Y]
  rw [charFun_map_mul_comp (h i).aemeasurable, (h i).map_eq, charFun_gaussianReal]
  simp [sq_abs, mul_pow, neg_div]

variable (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]

structure Isonormal (P : Measure Ω) where
  W : K →ₗᵢ[ℝ] Lp ℝ 2 P
  law : ∀ (f : K) (r : ℝ), charFun (P.map (W f)) r = gaussCF (‖f‖^2) r

theorem isonormal_exists [CompleteSpace K] :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω,
      IsProbabilityMeasure P ∧ Nonempty (Isonormal K P) := by
  obtain ⟨w, u, _⟩ := exists_hilbertBasis ℝ K
  obtain ⟨Ω, mΩ, P, X, _, h, ind, hP⟩ := exists_iid w (gaussianReal 0 1)
  have hv := orthogonal_normals (E := ℝ) h ind
  let W := hv.linearIsometry.comp u.repr.toLinearIsometry
  refine ⟨Ω, mΩ, P, hP, ⟨W, ?_⟩⟩
  intro f r
  have hs : HasSum (fun i => times (h i) (u.repr f i)) (W f) :=
    hv.hasSum_linearIsometry (u.repr f)
  have ht : HasSum (fun i => ‖u.repr f i‖ ^ 2) (‖f‖^2) := by
    simpa only [HilbertBasis.repr_apply_apply] using u.hasSum_norm_inner_sq f
  have hc : Continuous (fun v => gaussCF v r) := by unfold gaussCF; fun_prop
  refine tendsto_nhds_unique ((continuous_cf r).continuousAt.tendsto.comp hs)
    ((hc.continuousAt.tendsto.comp ht).congr ?_)
  exact fun s => (finite_cf h ind (u.repr f) r s).symm

end Weiss

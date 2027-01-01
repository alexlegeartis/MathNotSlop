import Strong
import AtomNorm
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.LinearAlgebra.Isomorphisms
open Set Filter Finset
open scoped OnePoint Topology
namespace VN
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜]

/-- At every positive time the adjoint annihilates the mass at infinity.
This follows from actual tail eigenfunctions, not a Markov assumption. -/
theorem mass_adj_zero {t : NNReal} (ht : 0 < t) (μ : Dual 𝕜) :
    mass (adj t μ) = 0 := by
  have H := mass_tendsto (adj t μ)
  have hlim : Tendsto (fun n => adj t μ (tail n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a:=fun n : ℕ => (qTime t:ℝ)^n*‖μ‖)
    · intro n
      rw [adj_apply,T_tail,map_smul,smul_eq_mul,norm_mul,RCLike.norm_ofReal,
        abs_of_nonneg (pow_nonneg (qTime t).2.1 _)]
      exact mul_le_mul_of_nonneg_left (by simpa [tail_norm] using μ.le_opNorm (tail n)) (pow_nonneg (qTime t).2.1 _)
    · simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (qTime t).2.1 (qTime_lt_one ht)).mul_const ‖μ‖
  exact tendsto_nhds_unique H hlim

/-- Literal sun-dual predicate: norm continuity of the adjoint at t=0. -/
def SunCondition (μ : Dual 𝕜) : Prop :=
  Tendsto (fun t : NNReal => adj t μ) (𝓝 0) (𝓝 μ)

lemma sun_mass_zero {μ : Dual 𝕜} (h : SunCondition μ) : mass μ = 0 := by
  let τ : ℕ → NNReal := fun n => 1/(↑n+1)
  have hτ : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hτp (n : ℕ) : 0 < τ n := by dsimp [τ]; positivity
  have hh := ((massCLM : Dual 𝕜 →L[𝕜] 𝕜).continuous.tendsto μ).comp (h.comp hτ)
  have he : (fun n : ℕ => mass (adj (τ n) μ)) = fun _ => 0 := by
    funext n
    exact mass_adj_zero (hτp n) μ
  change Tendsto (fun n : ℕ => mass (adj (τ n) μ)) atTop (𝓝 (mass μ)) at hh
  rw [he] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds

lemma finite_orbit_cont (a : ℕ → 𝕜) (N : ℕ) :
    Continuous (fun t : NNReal => adj t (∑ n ∈ range N, a n • (point (↑n) : Dual 𝕜))) := by
  induction N with
  | zero =>
    have h : ∀ t : NNReal, adj t (0 : Dual 𝕜) = 0 := by intro t; ext f; rfl
    simp only [range_zero,sum_empty,h]
    exact continuous_const
  | succ N ih =>
    simp_rw [sum_range_succ,adj_add,adj_smul]
    exact ih.add ((point_cont (𝕜:=𝕜) N).const_smul (a N))

theorem zero_mass_orbit {μ : Dual 𝕜} (h : mass μ = 0) :
    Continuous (fun t : NNReal => adj t μ) := by
  let μn : ℕ → Dual 𝕜 := fun N => ∑ n ∈ range N, coeff μ n • point (↑n)
  have hc : Tendsto μn atTop (𝓝 μ) := by
    have H := (atomic_summable μ).hasSum.tendsto_sum_nat
    change Tendsto μn atTop (𝓝 (atomic μ)) at H
    have hu : μ = atomic μ := by
      calc
        μ = mass μ • point ∞ + atomic μ := atomic_rep μ
        _ = atomic μ := by
          have hz : (0:𝕜) • (point (∞:K) : Dual 𝕜) = 0 := by
            ext f
            change (0:𝕜) * f ∞ = 0
            simp
          rw [h,hz,zero_add]
    rw [← hu] at H
    exact H
  exact adj_cont_limit hc (fun N => finite_orbit_cont (coeff μ) N)

theorem sun_iff (μ : Dual 𝕜) : SunCondition μ ↔ mass μ = 0 :=
  ⟨sun_mass_zero,fun h => by
    have H := (zero_mass_orbit h).continuousAt (x:=0)
    simpa only [SunCondition,ContinuousAt,adj_zero] using H⟩

/-- The actual closed linear sun-dual subspace (now identified by mass zero). -/
def Sun (𝕜 : Type*) [RCLike 𝕜] : Submodule 𝕜 (Dual 𝕜) := (massCLM : Dual 𝕜 →L[𝕜] 𝕜).ker
lemma mem_Sun (μ : Dual 𝕜) : μ ∈ Sun 𝕜 ↔ SunCondition μ := (sun_iff μ).symm
lemma mem_Sun_mass (μ : Dual 𝕜) : μ ∈ Sun 𝕜 ↔ mass μ = 0 := Iff.rfl
instance sun_closed : IsClosed (Sun 𝕜 : Set (Dual 𝕜)) := (massCLM : Dual 𝕜 →L[𝕜] 𝕜).isClosed_ker

lemma sun_contains_finite (n : ℕ) : (point (↑n) : Dual 𝕜) ∈ Sun 𝕜 := mass_nat n
lemma infinity_not_sun : (point (∞:K) : Dual 𝕜) ∉ Sun 𝕜 := by
  rw [mem_Sun_mass,mass_inf]
  exact one_ne_zero

lemma quotient_norm_eq (μ : Dual 𝕜) :
    ‖(Submodule.Quotient.mk μ : Dual 𝕜 ⧸ Sun 𝕜)‖ = ‖mass μ‖ := by
  apply le_antisymm
  · have hm : μ - mass μ • point ∞ ∈ Sun 𝕜 := by
      change massCLM (μ-mass μ • point ∞) = 0
      rw [map_sub,map_smul,massCLM_apply,massCLM_apply,mass_inf]
      simp
    rw [(Submodule.Quotient.eq (Sun 𝕜)).mpr hm]
    calc
      _ ≤ ‖mass μ • (point ∞ : Dual 𝕜)‖ := Submodule.Quotient.norm_mk_le _ _
      _ = ‖mass μ‖ := by rw [norm_smul,point_norm,mul_one]
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨ν,hν,hνnorm⟩ := Submodule.Quotient.norm_mk_lt
      (Submodule.Quotient.mk μ : Dual 𝕜 ⧸ Sun 𝕜) hε
    have hm := (Submodule.Quotient.eq (Sun 𝕜)).mp hν
    change massCLM (ν-μ)=0 at hm
    rw [map_sub,massCLM_apply,massCLM_apply] at hm
    rw [← sub_eq_zero.mp hm]
    exact (mass_norm ν).trans hνnorm.le

lemma mass_surj : Function.Surjective (massCLM : Dual 𝕜 →L[𝕜] 𝕜) := by
  intro a
  refine ⟨a • point ∞,?_⟩
  rw [map_smul,massCLM_apply,mass_inf,smul_eq_mul,mul_one]

/-- The quotient is exactly the scalar field, isometrically and linearly. -/
def quotientEquiv : (Dual 𝕜 ⧸ Sun 𝕜) ≃ₗᵢ[𝕜] 𝕜 where
  toLinearEquiv := (massCLM : Dual 𝕜 →L[𝕜] 𝕜).toLinearMap.quotKerEquivOfSurjective mass_surj
  norm_map' x := by
    obtain ⟨μ,rfl⟩ := Submodule.Quotient.mk_surjective (Sun 𝕜) x
    exact (quotient_norm_eq μ).symm

lemma quotient_positive_zero {t : NNReal} (ht : 0 < t) (μ : Dual 𝕜) :
    (Submodule.Quotient.mk (adj t μ) : Dual 𝕜 ⧸ Sun 𝕜) = 0 :=
  (Submodule.Quotient.mk_eq_zero (Sun 𝕜)).mpr (mass_adj_zero ht μ)

/-- All dual orbits are strongly continuous at every positive time,
even those not continuous at 0. -/
theorem adj_cont_positive (μ : Dual 𝕜) {t : NNReal} (ht : 0 < t) :
    ContinuousAt (fun s : NNReal => adj s μ) t := by
  let c : NNReal := t/2
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : c < t := by dsimp [c]; exact div_lt_self ht (by norm_num)
  let G : NNReal → NNReal := fun s => Real.toNNReal ((s:ℝ)-(c:ℝ))
  have hG : Continuous G := continuous_real_toNNReal.comp (NNReal.continuous_coe.sub continuous_const)
  have hF := (zero_mass_orbit (mass_adj_zero hc μ)).comp hG
  apply hF.continuousAt.congr
  filter_upwards [Ioi_mem_nhds hc'] with s hs
  change adj (G s) (adj c μ) = adj s μ
  rw [← adj_add_time]
  have he : c+G s = s := by
    apply Subtype.ext
    change (c:ℝ)+↑(Real.toNNReal ((s:ℝ)-(c:ℝ))) = (s:ℝ)
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr (by exact_mod_cast hs.le))]
    ring
  rw [he]

#print axioms sun_iff
#print axioms quotientEquiv
#print axioms adj_cont_positive
#print axioms quotient_positive_zero
end
end VN

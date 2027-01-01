import Heat
import Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convolution

open MeasureTheory Set Filter Topology
open scoped BigOperators
noncomputable section
namespace BlockSums

theorem k_scale {s : ℝ} (hs : 0<s) (z : ℝ) :
    k (s^2) (s*z)=s⁻¹*k 1 z := by
  have H : Real.sqrt (4*Real.pi*s^2)=Real.sqrt (4*Real.pi)*s := by
    rw [Real.sqrt_mul (by positivity : 0≤4*Real.pi),Real.sqrt_sq_eq_abs,abs_of_pos hs]
  have HE : -(1/(4*s^2))*(s*z)^2=-(1/4)*z^2 := by
    field_simp [hs.ne']
  unfold k
  rw [H,mul_inv,HE]
  simp
  ring

theorem heat_scale (n : ℕ) {s : ℝ} (hs : 0<s) (z : V n) :
    heat n (s^2) (s • z) = (s⁻¹)^n * heat n 1 z := by
  unfold heat
  simp_rw [Pi.smul_apply,smul_eq_mul,k_scale hs]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem conv_scaled {n : ℕ} (F : V n→ℝ) {s : ℝ} (hs : 0<s) (x : V n) :
    conv F (heat n (s^2)) x =
      ∫ z : V n,F (x-s•z)*heat n 1 z := by
  let G := fun z : V n => F (x-z)*heat n (s^2) z
  have hsub : (∫ z, G (x-z))=∫ z,G z :=
    integral_sub_left_eq_self G volume x
  have hsub' : (∫ z, G (x-z))=conv F (heat n (s^2)) x := by
    unfold conv G
    simp
  rw [← hsub',hsub]
  have hscale := Measure.integral_comp_smul_of_nonneg (volume : Measure (V n)) G s (hR:=hs.le)
  have hn : Module.finrank ℝ (V n)=n := by simp [V]
  rw [hn,smul_eq_mul] at hscale
  have hG : (fun z : V n=>G (s•z)) = fun z=>(s⁻¹)^n*(F (x-s•z)*heat n 1 z) := by
    funext z
    unfold G
    rw [heat_scale n hs]
    ring
  rw [hG,integral_const_mul,inv_pow] at hscale
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hs.ne')) hscale).symm

/-- Gaussian approximate identity at every continuity point of a bounded
density. This is the actual dominated convergence argument after scaling. -/
theorem approx {n : ℕ} {F : V n→ℝ} (hF : IsDensity F) (hB : BoundedFn F)
    {x : V n} (hx : ContinuousAt F x) :
    Tendsto (fun s : ℝ=>conv F (heat n (s^2)) x)
      (𝓝[>] (0:ℝ)) (𝓝 (F x)) := by
  obtain ⟨B,hB⟩ := hB
  have H : Tendsto (fun s : ℝ=>∫ z : V n,F (x-s•z)*heat n 1 z)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ z : V n,F x*heat n 1 z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z : V n=>B*heat n 1 z)
    · apply Eventually.of_forall
      intro s
      exact ((hF.1.comp (measurable_const.sub (continuous_const_smul s).measurable)).mul
        (heat_cont n 1).measurable).aestronglyMeasurable
    · apply Eventually.of_forall
      intro s
      apply Eventually.of_forall
      intro z
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (heat_pos n (by norm_num : (0:ℝ)<1) z)]
      exact mul_le_mul_of_nonneg_right (hB _) (heat_pos n (by norm_num : (0:ℝ)<1) z).le
    · exact (heat_integrable n (by norm_num : (0:ℝ)<1)).const_mul _
    · apply Eventually.of_forall
      intro z
      have hC : ContinuousAt (fun s : ℝ => x-s•z) (0:ℝ) := by fun_prop
      have hL : Tendsto (fun s : ℝ=>x-s•z) (𝓝[>] (0:ℝ)) (𝓝 x) := by
        simpa using hC.tendsto.mono_left nhdsWithin_le_nhds
      exact (hx.tendsto.comp hL).mul tendsto_const_nhds
  rw [integral_const_mul,heat_integral n (by norm_num : (0:ℝ)<1),mul_one] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (conv_scaled F hs x).symm

end BlockSums

import Companion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
open Real Set Filter Function MeasureTheory
open scoped Topology Raissouli
namespace Raissouli

def Zarg (u:ℝ) : ℝ := (u^2+1)/(2*u)
def zintegrand (Z:ℝ→ℝ) (u:ℝ) : ℝ := (1/u)*Z (Zarg u)

theorem Zarg_ge_one {u:ℝ} (hu:0<u) : 1≤Zarg u := by
  unfold Zarg
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg (u-1)]

theorem Zarg_cont : ContinuousOn Zarg (Ioi 0) := by
  unfold Zarg
  exact ((continuous_id.pow 2).add continuous_const).continuousOn.div
    (continuous_const.mul continuous_id).continuousOn
    (fun u hu=>by change 2*u≠0; exact mul_ne_zero (by norm_num) (ne_of_gt (show 0<u from hu)))

theorem zintegrand_cont {Z:ℝ→ℝ} (hZ:ContinuousOn Z (Ici 1)) :
    ContinuousOn (zintegrand Z) (Ioi 0) := by
  unfold zintegrand
  apply (continuousOn_const.div continuous_id.continuousOn (fun u hu=>ne_of_gt (show 0<u from hu))).mul
  exact hZ.comp Zarg_cont (fun u hu=>Zarg_ge_one hu)

def zprim (Z:ℝ→ℝ) (u:ℝ) : ℝ := ∫ v in (1:ℝ)..u,zintegrand Z v

theorem zprim_derivative {Z:ℝ→ℝ} (hZ:ContinuousOn Z (Ici 1)) {u:ℝ} (hu:0<u) :
    HasDerivAt (zprim Z) (zintegrand Z u) u := by
  have H := zintegrand_cont hZ
  have hsub : uIcc (1:ℝ) u⊆Ioi 0 := by
    intro x hx
    change min 1 u≤x ∧ x≤max 1 u at hx
    exact (lt_min (by norm_num : (0:ℝ)<1) hu).trans_le hx.1
  have hi : IntervalIntegrable (zintegrand Z) volume 1 u := (H.mono hsub).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hi
    (H.stronglyMeasurableAtFilter isOpen_Ioi u hu)
    (H.continuousAt (isOpen_Ioi.mem_nhds hu))

theorem fromZ_gen {Z:ℝ→ℝ} {x:ℝ} (hx:0<x) :
    (x-1)/fromZ Z x 1= -zprim Z (x⁻¹) := by
  unfold fromZ zprim zintegrand Zarg
  by_cases he:x=1
  · subst x
    simp
  · rw [if_neg he,div_div_eq_mul_div,one_div]
    field_simp [sub_ne_zero.mpr he,sub_ne_zero.mpr (Ne.symm he)]
    <;> ring

theorem fromZ_derivative {Z:ℝ→ℝ} (hZ:ContinuousOn Z (Ici 1)) {x:ℝ} (hx:0<x) :
    HasDerivAt (fun y:ℝ=>(y-1)/fromZ Z y 1) (Z (Zarg x)/x) x := by
  have H := ((zprim_derivative hZ (inv_pos.mpr hx)).comp x (hasDerivAt_inv hx.ne')).neg
  have H' : HasDerivAt (fun y:ℝ=> -zprim Z (y⁻¹)) (Z (Zarg x)/x) x := by
    convert H using 1 <;> try rfl
    have hz : Zarg (x⁻¹)=Zarg x := by
      unfold Zarg
      field_simp [hx.ne']
      <;> ring
    change Z (Zarg x)/x= -(zintegrand Z (x⁻¹)* -(x^2)⁻¹)
    unfold zintegrand
    rw [hz,one_div,inv_inv]
    field_simp [hx.ne']
    <;> ring
  apply H'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact fromZ_gen hy

theorem representation_direct : ProfileRepresentationPrior := by
  intro Z hZ _ t ht
  unfold reg
  rw [(fromZ_derivative hZ (Real.exp_pos t)).deriv]
  have hz : Zarg (Real.exp t)=C t := by
    unfold Zarg
    rw [Real.cosh_eq,Real.exp_neg]
    field_simp [Real.exp_ne_zero t]
    <;> ring
  rw [hz]
  field_simp [Real.exp_ne_zero t]
end Raissouli

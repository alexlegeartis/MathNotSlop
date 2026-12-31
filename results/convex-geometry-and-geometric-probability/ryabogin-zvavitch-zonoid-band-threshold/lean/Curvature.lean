import Faces
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace RZ
variable {n : ℕ}
local notation "oo" => ((⊤ : ENat) : WithTop ENat)

theorem homogeneous_smooth {h : F n} (hs : Smooth h) :
    ContDiffOn ℝ oo (homogeneous h) ({0}ᶜ : Set (E n)) := by
  obtain ⟨H,hH,he⟩ := hs
  have hn : ContDiffOn ℝ oo (fun w : E n => ‖w‖) ({0}ᶜ : Set (E n)) :=
    ContDiffOn.norm ℝ contDiffOn_id (fun _ hw => hw)
  have hi : ContDiffOn ℝ oo (fun w : E n => ‖w‖⁻¹) ({0}ᶜ : Set (E n)) :=
    hn.inv (fun _ hw => norm_ne_zero_iff.mpr hw)
  have hnorm : ContDiffOn ℝ oo (fun w : E n => ‖w‖⁻¹ • w) ({0}ᶜ : Set (E n)) := hi.smul contDiffOn_id
  have hprod := hn.mul (hH.comp_contDiffOn hnorm)
  refine hprod.congr ?_
  intro w hw
  have h0 : w ≠ 0 := hw
  simp [homogeneous,h0,he,Function.comp_def]

theorem homogeneous_shift (h : F n) (r : ℝ) (w : E n) :
    homogeneous h w = homogeneous (fun u => h u-r) w + r*‖w‖ := by
  by_cases hw : w = 0
  · simp [homogeneous,hw]
  · simp only [homogeneous,hw,dite_false]; ring

theorem homogeneous_dominates {h : F n} {p : E n} (hp : p ∈ Wulff h) (w : E n) :
    ⟪p,w⟫ ≤ homogeneous h w := by
  by_cases hw : w = 0
  · simp [homogeneous,hw]
  · have H := mul_le_mul_of_nonneg_left (hp (normalize w hw)) (norm_nonneg w)
    rw [inner_normalize_mul] at H
    simpa [homogeneous,hw] using H

theorem homogeneous_attains {h : F n} (hh : IsSupport h) {w : E n} (hw : w ≠ 0) :
    ∃ p ∈ Wulff h, ⟪p,w⟫ = homogeneous h w := by
  obtain ⟨p,hp,hall⟩ := hh (normalize w hw)
  refine ⟨p,hall,?_⟩
  have H := congrArg (fun z : ℝ => ‖w‖ * z) hp
  rw [inner_normalize_mul] at H
  simpa [homogeneous,hw] using H

def line (u : S n) (v : E n) (t : ℝ) : E n := (u : E n)+t•v

theorem tangent_line_ne_zero {u : S n} {v : E n} (hv : ⟪(u : E n),v⟫ = 0) (t : ℝ) : line u v t ≠ 0 := by
  have H : ⟪(u : E n),line u v t⟫ = 1 := by
    simp [line,inner_add_right,real_inner_smul_right,hv]
  intro h; rw [h,inner_zero_right] at H; norm_num at H

theorem line_smooth (u : S n) (v : E n) : ContDiff ℝ oo (line u v) := contDiff_const.add (contDiff_id.smul_const v)

theorem line_homogeneous_smooth {h : F n} (hs : Smooth h) (u : S n) (v : E n)
    (hv : ⟪(u : E n),v⟫ = 0) : ContDiff ℝ oo (fun t => homogeneous h (line u v t)) := by
  apply contDiffOn_univ.mp
  exact (homogeneous_smooth hs).comp (line_smooth u v).contDiffOn
    (fun t _ => tangent_line_ne_zero hv t)

theorem line_support_convex {h : F n} (hh : IsSupport h) (u : S n) (v : E n)
    (hv : ⟪(u : E n),v⟫ = 0) : ConvexOn ℝ univ (fun t => homogeneous h (line u v t)) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨p,hp,hpmax⟩ := homogeneous_attains hh (tangent_line_ne_zero hv (a*x+b*y))
  have hline : line u v (a*x+b*y) = a • line u v x + b • line u v y := by
    unfold line; simp only [smul_add,smul_smul,add_smul]
    rw [show a • (u : E n) + (a*x) • v + (b • (u : E n) + (b*y) • v) =
      (a • (u : E n)+b • (u : E n)) + ((a*x) • v+(b*y) • v) by abel]
    have hu : a • (u : E n) + b • (u : E n) = (u : E n) := by rw [← add_smul,hab,one_smul]
    rw [hu]
  change homogeneous h (line u v (a*x+b*y)) ≤ a * homogeneous h (line u v x) + b * homogeneous h (line u v y)
  rw [← hpmax,hline,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left (homogeneous_dominates hp _) ha)
    (mul_le_mul_of_nonneg_left (homogeneous_dominates hp _) hb)

theorem line_support_second_nonneg {h : F n} (hs : Smooth h) (hh : IsSupport h)
    (u : S n) (v : E n) (hv : ⟪(u : E n),v⟫ = 0) :
    0 ≤ deriv (deriv (fun t => homogeneous h (line u v t))) 0 := by
  have hdiff := (line_homogeneous_smooth hs u v hv).differentiable (by norm_num : oo ≠ 0)
  have hmon := (line_support_convex hh u v hv).monotoneOn_deriv (fun t _ => hdiff t)
  exact Monotone.deriv_nonneg (fun a b hab => hmon (mem_univ a) (mem_univ b) hab)

theorem line_norm_eq (u : S n) (v : E n) (hv : ⟪(u : E n),v⟫ = 0) (t : ℝ) :
    ‖line u v t‖ = Real.sqrt (1 + t^2 * ‖v‖^2) := by
  have H : ‖line u v t‖^2 = 1+t^2*‖v‖^2 := by
    unfold line; rw [norm_add_sq_real,real_inner_smul_right,hv]
    simp [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [← H,Real.sqrt_sq (norm_nonneg _)]

theorem line_norm_deriv (u : S n) (v : E n) (hv : ⟪(u : E n),v⟫ = 0) (t : ℝ) :
    deriv (fun s => ‖line u v s‖) t = t*‖v‖^2 / Real.sqrt (1+t^2*‖v‖^2) := by
  have he : (fun s => ‖line u v s‖) = fun s => Real.sqrt (1+s^2*‖v‖^2) := funext (line_norm_eq u v hv)
  rw [he]
  have H := ((hasDerivAt_id t).pow 2 |>.mul_const (‖v‖^2)).const_add 1
  have hd := H.sqrt (by dsimp; positivity)
  convert hd.deriv using 1 <;> simp [id] <;> ring

theorem line_norm_second (u : S n) (v : E n) (hv : ⟪(u : E n),v⟫ = 0) :
    deriv (deriv (fun t => ‖line u v t‖)) 0 = ‖v‖^2 := by
  have he : deriv (fun s => ‖line u v s‖) = fun t => t*‖v‖^2 / Real.sqrt (1+t^2*‖v‖^2) :=
    funext (line_norm_deriv u v hv)
  rw [he]
  have H := ((hasDerivAt_id (0:ℝ)).pow 2 |>.mul_const (‖v‖^2)).const_add 1
  have Hs := H.sqrt (by dsimp; positivity)
  have Hd := ((hasDerivAt_id (0:ℝ)).mul_const (‖v‖^2)).div Hs (by dsimp; norm_num)
  convert Hd.deriv using 1 <;> simp [id, Pi.div_def]


theorem line_hasDerivAt (u : S n) (v : E n) (t : ℝ) : HasDerivAt (line u v) v t := by
  have H := (hasDerivAt_const t (u : E n)).add ((hasDerivAt_id t).smul_const v)
  have he : ((fun _ : ℝ => (u : E n)) + (fun y : ℝ => id y • v)) = line u v := rfl
  rw [he] at H
  simpa only [one_smul,zero_add] using H

theorem homogeneous_smoothAt {h : F n} (hs : Smooth h) {w : E n} (hw : w ≠ 0) :
    ContDiffAt ℝ oo (homogeneous h) w :=
  (homogeneous_smooth hs).contDiffAt (isOpen_compl_singleton.mem_nhds hw)

theorem line_second_eq_hessian {h : F n} (hs : Smooth h) (u : S n) (v : E n)
    (hv : ⟪(u : E n),v⟫ = 0) :
    deriv (deriv (fun t => homogeneous h (line u v t))) 0 =
      (fderiv ℝ (fderiv ℝ (homogeneous h)) (u : E n) v) v := by
  have he : deriv (fun t => homogeneous h (line u v t)) =
      fun t => fderiv ℝ (homogeneous h) (line u v t) v := by
    funext t
    have H := (homogeneous_smoothAt hs (tangent_line_ne_zero hv t)).differentiableAt (by norm_num : oo ≠ 0)
    exact (H.hasFDerivAt.comp_hasDerivAt t (line_hasDerivAt u v t)).deriv
  rw [he]
  have hf : ContDiffAt ℝ (1 : WithTop ENat) (fderiv ℝ (homogeneous h)) (line u v 0) :=
    (homogeneous_smoothAt hs (tangent_line_ne_zero hv 0)).fderiv_right (by change (↑(2:ENat) : WithTop ENat) ≤ ↑(⊤:ENat); exact_mod_cast (le_top : (2:ENat) ≤ ⊤))
  have H := (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (line_hasDerivAt u v 0)
  have H' := H.clm_apply (hasDerivAt_const (0:ℝ) v)
  simpa [line,Function.comp_def] using H'.deriv

-- The elementary support criterion used in the original prose, discharged
-- in Lean rather than carried as another external premise.
theorem rolling_hessian (n : ℕ) : RollingHessian n := by
  intro h hs r hr hh
  refine ⟨homogeneous_smooth hs,?_⟩
  intro u v hv hv0
  let h0 : F n := fun u => h u-r
  have hs0 : Smooth h0 := by
    obtain ⟨H,hH,he⟩ := hs
    exact ⟨fun w => H w-r,hH.sub contDiff_const,fun u => by simp [h0,he]⟩
  let f0 : ℝ → ℝ := fun t => homogeneous h0 (line u v t)
  let N : ℝ → ℝ := fun t => ‖line u v t‖
  have hfc : ContDiff ℝ oo f0 := line_homogeneous_smooth hs0 u v hv
  have hNc : ContDiff ℝ oo N := (line_smooth u v).norm ℝ (tangent_line_ne_zero hv)
  have he : (fun t => homogeneous h (line u v t)) = fun t => f0 t+r*N t := by
    funext t; exact homogeneous_shift h r (line u v t)
  have hdf := hfc.differentiable (by norm_num : oo ≠ 0)
  have hdN := hNc.differentiable (by norm_num : oo ≠ 0)
  have hf2 : ContDiff ℝ 2 f0 := hfc.of_le (by change (↑(2:ENat) : WithTop ENat) ≤ ↑(⊤:ENat); exact_mod_cast (le_top : (2:ENat) ≤ ⊤))
  have hN2 : ContDiff ℝ 2 N := hNc.of_le (by change (↑(2:ENat) : WithTop ENat) ≤ ↑(⊤:ENat); exact_mod_cast (le_top : (2:ENat) ≤ ⊤))
  have hdf2 := hf2.differentiable_deriv_two
  have hdN2 := hN2.differentiable_deriv_two
  have hder : deriv (fun t => homogeneous h (line u v t)) = fun t => deriv f0 t + r*deriv N t := by
    rw [he]; funext t
    rw [deriv_fun_add (hdf t) ((hdN t).const_mul r),deriv_const_mul_field]
  rw [← line_second_eq_hessian hs u v hv,hder,deriv_fun_add (hdf2 0) ((hdN2 0).const_mul r),deriv_const_mul_field]
  have hnon : 0 ≤ deriv (deriv f0) 0 := line_support_second_nonneg hs0 hh u v hv
  have hNval : deriv (deriv N) 0 = ‖v‖^2 := line_norm_second u v hv
  rw [hNval]
  exact add_pos_of_nonneg_of_pos hnon (mul_pos hr (sq_pos_of_pos (norm_pos_iff.mpr hv0)))

end RZ

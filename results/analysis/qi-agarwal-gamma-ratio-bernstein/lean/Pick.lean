import PhaseBoundary
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
open Set Filter Topology Metric
namespace GammaRatio
noncomputable section

def powerExt (p : LogGammaPrior) (h a : ℝ) (z : ℂ) : ℂ := Complex.exp ((a:ℂ)*(p.L (z+h)-p.L z))
lemma shift_slit {z:ℂ} (hz:z∈Complex.slitPlane) {h:ℝ} (hh:0≤h) : z+(h:ℂ)∈Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  simp only [Complex.add_re,Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,add_zero]
  rcases hz with hz|hz
  · exact Or.inl (by linarith)
  · exact Or.inr hz
lemma powerExt_holo (p : LogGammaPrior) {h:ℝ} (hh:0<h) (a:ℝ) :
    DifferentiableOn ℂ (powerExt p h a) Complex.slitPlane := by
  unfold powerExt
  apply Complex.differentiable_exp.differentiableOn.comp
  · apply DifferentiableOn.const_mul
    exact (p.holo.comp (differentiable_id.add_const (h:ℂ)).differentiableOn
      (fun z hz=>shift_slit hz hh.le)).sub p.holo
  · exact mapsTo_univ _ _
lemma powerExt_real (p : LogGammaPrior) {h:ℝ} (hh:0<h) (a:ℝ) {x:ℝ} (hx:0<x) :
    powerExt p h a x = (R h a x:ℂ) := by
  unfold powerExt R
  rw [← Complex.ofReal_add,p.real_eq (x+h) (by linarith),p.real_eq x hx]
  rw [← Complex.ofReal_sub,← Complex.ofReal_mul,← Complex.ofReal_exp]
  congr 1
  rw [Real.rpow_def_of_pos (ratio_pos hh hx)]
  unfold ratio
  congr 1
  rw [Real.log_div (Real.Gamma_pos_of_pos (by linarith : 0<x+h)).ne' (Real.Gamma_pos_of_pos hx).ne',mul_comm]
lemma powerExt_im (p : LogGammaPrior) (h a:ℝ) (z:ℂ) :
    (powerExt p h a z).im =
      Real.exp (((a:ℂ)*(p.L (z+h)-p.L z)).re)*Real.sin (a*phase p h z) := by
  unfold powerExt phase
  rw [Complex.exp_im,Complex.mul_im]
  simp

lemma pick_sufficient (p : LogGammaPrior) {h a:ℝ} (hh:0<h) (ha:0<a)
    (hm:a*(⌈h⌉₊:ℝ)≤1) : CBF (R h a) := by
  refine ⟨fun x hx=>(R_pos hh a hx).le,powerExt p h a,powerExt_holo p hh a,
    fun x hx=>powerExt_real p hh a hx,fun z hz=>?_⟩
  rw [powerExt_im]
  have hb := phase_bounds p hh hz
  have hlow : 0≤a*phase p h z := mul_nonneg ha.le hb.1
  have hhi : a*phase p h z≤Real.pi := calc
    _ ≤ a*((⌈h⌉₊:ℝ)*Real.pi) := mul_le_mul_of_nonneg_left hb.2 ha.le
    _ = (a*(⌈h⌉₊:ℝ))*Real.pi := by ring
    _ ≤ 1*Real.pi := mul_le_mul_of_nonneg_right hm Real.pi_pos.le
    _ = _ := one_mul _
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hlow hhi)

/-- The actual slit-plane identity principle, not a chosen branch hypothesis. -/
lemma slit_unique {F H:ℂ→ℂ} (hF:DifferentiableOn ℂ F Complex.slitPlane)
    (hH:DifferentiableOn ℂ H Complex.slitPlane)
    (heq:∀ x:ℝ,0<x→F x=H x) : EqOn F H Complex.slitPlane := by
  apply (hF.analyticOnNhd Complex.isOpen_slitPlane).eqOn_of_preconnected_of_mem_closure
    (hH.analyticOnNhd Complex.isOpen_slitPlane) (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected
    (z₀:=1) Complex.one_mem_slitPlane
  rw [Metric.mem_closure_iff]
  intro ε hε
  let r : ℝ := ε/2
  have hr : 0<r := by positivity
  refine ⟨((1+r:ℝ):ℂ),⟨heq _ (by linarith),?_⟩,?_⟩
  · change ((1+r:ℝ):ℂ)≠1
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  · change dist ((1:ℝ):ℂ) ((1+r:ℝ):ℂ)<ε
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,show (1:ℝ)-(1+r) = -r by ring,norm_neg,Real.norm_of_nonneg hr.le]
    dsimp [r]; linarith

lemma sin_neg_between {t:ℝ} (hl:Real.pi<t) (hu:t<2*Real.pi) : Real.sin t<0 := by
  have hh := Real.sin_pos_of_pos_of_lt_pi (show 0<t-Real.pi by linarith) (show t-Real.pi<Real.pi by linarith)
  rw [show t=(t-Real.pi)+Real.pi by ring,Real.sin_add_pi]
  linarith

lemma pick_necessary_within_BF (p:LogGammaPrior) {h a:ℝ} (hh:0<h) (ha:0<a)
    (ha1:a≤1) (hah:h*a≤1) (hcbf:CBF (R h a)) : a*(⌈h⌉₊:ℝ)≤1 := by
  by_contra! hbad
  have hceil : (⌈h⌉₊:ℝ)<h+1 := Nat.ceil_lt_add_one hh.le
  have h2 : a*(⌈h⌉₊:ℝ)<2 := by
    have ht := mul_lt_mul_of_pos_left hceil ha
    nlinarith
  obtain ⟨z,hz,hlo⟩ := phase_near_ceiling p hh ha hbad
  have hb := phase_bounds p hh hz
  have hhi : a*phase p h z<2*Real.pi := calc
    _ ≤ a*((⌈h⌉₊:ℝ)*Real.pi) := mul_le_mul_of_nonneg_left hb.2 ha.le
    _ = (a*(⌈h⌉₊:ℝ))*Real.pi := by ring
    _ < _ := mul_lt_mul_of_pos_right h2 Real.pi_pos
  have hneg : (powerExt p h a z).im<0 := by
    rw [powerExt_im]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sin_neg_between hlo hhi)
  obtain ⟨_,F,hF,hFr,hFi⟩ := hcbf
  have he := slit_unique hF (powerExt_holo p hh a) (fun x hx=>
    (hFr x hx).trans (powerExt_real p hh a hx).symm)
  have hz' : z∈Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr hz.ne')
  rw [← he hz'] at hneg
  exact (not_lt_of_ge (hFi z hz)) hneg
end
end GammaRatio

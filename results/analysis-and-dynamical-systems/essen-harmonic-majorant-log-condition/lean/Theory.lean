import Majorant
import Boundary
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Complex Real Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace Essen

def HarmonicMajorant {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U:Set E) (v:E→ℝ) : Prop :=
  ∃ H:E→ℝ,HarmonicOnNhd H U ∧ ∀ x∈U,v x ≤ H x

structure LeastMajorant {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U:Set E) (v ψ:E→ℝ) : Prop where
  harmonic : HarmonicOnNhd ψ U
  majorizes : ∀ x∈U,v x ≤ ψ x
  least : ∀ H:E→ℝ,HarmonicOnNhd H U→(∀ x∈U,v x ≤ H x)→∀ x∈U,ψ x ≤ H x

def LinearGrowth {E:Type*} [Norm E] (U:Set E) (ψ:E→ℝ) : Prop :=
  ∃ M R:ℝ,0 ≤ M ∧ 0 ≤ R ∧ ∀ x∈U,R ≤ ‖x‖→ψ x ≤ M*‖x‖

def UnboundedNorm {E:Type*} [Norm E] (U:Set E) : Prop :=
  ∀ R:ℝ, ∃ x∈U,R<‖x‖

def absRe (z:ℂ):ℝ := |z.re|
def logRe (z:ℂ):ℝ := Phi z.re

def phiPos (u:ℝ):ℝ := max (u*Real.log u) 0

lemma phi_eq (u:ℝ) : Phi u=phiPos |u| := by
  unfold Phi phiPos
  rw [mul_max_of_nonneg _ _ (abs_nonneg u),mul_zero]

lemma phiPos_convex : ConvexOn ℝ (Ici (0:ℝ)) phiPos := by
  exact Real.convexOn_mul_log.sup (convexOn_const _ (convex_Ici _))

lemma phiPos_mono : MonotoneOn phiPos (Ici (0:ℝ)) := by
  intro x hx y hy hxy
  unfold phiPos
  by_cases hx1:x ≤ 1
  · have hxlog:Real.log x ≤ 0:=by
      by_cases hx0:x=0
      · simp [hx0]
      · exact Real.log_nonpos hx hx1
    rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hx hxlog)]
    exact le_max_right _ _
  · have hx1':1<x:=lt_of_not_ge hx1
    have hlog:0 ≤ Real.log x:=Real.log_nonneg hx1'.le
    have hl:Real.log x ≤ Real.log y:=Real.log_le_log (by linarith) hxy
    exact max_le_max (mul_le_mul hxy hl hlog hy) le_rfl

lemma abs_convex : ConvexOn ℝ (univ:Set ℝ) abs := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  change |a*x+b*y| ≤ a*|x|+b*|y|
  calc
    _ ≤ |a*x|+|b*y| := abs_add_le _ _
    _ = _ := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]

lemma Phi_convex : ConvexOn ℝ univ Phi := by
  have habs:ConvexOn ℝ (univ:Set ℝ) abs:=abs_convex
  have hf:abs '' (univ:Set ℝ)⊆Ici (0:ℝ):=by rintro _ ⟨x,hx,rfl⟩; exact mem_Ici.mpr (abs_nonneg _)
  have hconv:Convex ℝ (abs '' (univ:Set ℝ)) := by
    have he:abs '' (univ:Set ℝ)=Ici (0:ℝ):=by
      ext x; constructor
      · intro hx; exact hf hx
      · intro hx; exact ⟨x,mem_univ _,abs_of_nonneg (mem_Ici.mp hx)⟩
    rw [he]; exact convex_Ici _
  have hpc:=phiPos_convex.subset hf hconv
  have hpm:=phiPos_mono.mono hf
  have hc:=hpc.comp habs hpm
  convert hc using 1
  funext u; exact phi_eq u

def halfKernel (w:ℂ) (t:ℝ) : ℝ :=
  w.re/(Real.pi*(w.re^2+(t-w.im)^2))
lemma kernel_real (R t:ℝ) : halfKernel (R:ℂ) t=cauchy R t := by simp [halfKernel,cauchy]

/-- Exact finite-boundary trace of a half-plane representation. Continuity
at every finite imaginary-axis point identifies the ordinary disk radial
limits away from the exceptional Cayley point z=1. -/
structure HalfTrace (f:ℂ→ℂ) (b:ℝ→ℂ) where
  extension : ℂ→ℂ
  repr : ∀ w∈half,extension w=f (inverseCayley w)
  values : ∀ t:ℝ,extension ((t:ℂ)*I)=b t
  cont : ∀ t:ℝ,ContinuousAt extension ((t:ℂ)*I)

def family_trace {p C:ℝ} (h:Good p C) : HalfTrace (F p C) (boundary p C) where
  extension w:=I*(G p C w-G p C 1)
  repr w hw:=by simp [F,cayley_inverse hw]
  values t:=rfl
  cont t:=by
    have hG: ContinuousAt (G p C) ((t:ℂ)*I) :=
      (G_hasDeriv h (by simp [Complex.mul_re])).continuousAt
    exact continuousAt_const.mul (hG.sub continuousAt_const)

def poissonCoord (f:ℂ→ℂ) (b:ℝ→ℂ) (C:ConformalImage f) (φ:ℝ→ℝ) (x:ℂ) : ℝ :=
  ∫ t:ℝ,halfKernel (cayley (C.inv x)) t*φ (b t).re

/-- Classical Hardy-space boundary and Poisson properties, general in
f,b and the nonnegative continuous convex function. These are the
standard Poisson H1 representation, harmonic-measure change of variables
under the Cayley map, Jensen's inequality, and mean-value/Fatou lower
bound for any harmonic majorant. None of the special log exponents,
existence constructions, or growth assertions are in this interface. -/
structure KnownHardyPoisson where
  abs_integrable : ∀ f b, H1 f→HalfTrace f b→
    Integrable (fun t=>cauchy 1 t*|(b t).re|)
  kernel_integrable : ∀ f b (C:ConformalImage f) φ,
    H1 f→HalfTrace f b→Continuous φ→(∀ t,0 ≤ φ t)→
    Integrable (fun t=>cauchy 1 t*φ (b t).re)→
    ∀ x∈f '' disk,Integrable (fun t=>halfKernel (cayley (C.inv x)) t*φ (b t).re)
  harmonic_integral : ∀ f b (C:ConformalImage f) φ,
    H1 f→HalfTrace f b→Continuous φ→(∀ t,0 ≤ φ t)→
    Integrable (fun t=>cauchy 1 t*φ (b t).re)→
    HarmonicOnNhd (poissonCoord f b C φ) (f '' disk)
  jensen_majorant : ∀ f b (C:ConformalImage f) φ,
    H1 f→HalfTrace f b→Continuous φ→ConvexOn ℝ univ φ→(∀ t,0 ≤ φ t)→
    Integrable (fun t=>cauchy 1 t*φ (b t).re)→
    ∀ x∈f '' disk,φ x.re ≤ poissonCoord f b C φ x
  fatou : ∀ f b (C:ConformalImage f) φ H,
    H1 f→HalfTrace f b→f 0=0→Continuous φ→(∀ t,0 ≤ φ t)→
    HarmonicOnNhd H (f '' disk)→(∀ x∈f '' disk,φ x.re ≤ H x)→
    Integrable (fun t=>cauchy 1 t*φ (b t).re)∧
      ∀ x∈f '' disk,poissonCoord f b C φ x ≤ H x

theorem poisson_least (K:KnownHardyPoisson) {f b} (C:ConformalImage f)
    (hf:H1 f) (hb:HalfTrace f b) (h0:f 0=0) {φ:ℝ→ℝ} (hcont:Continuous φ)
    (hcv:ConvexOn ℝ univ φ) (hn:∀ t,0 ≤ φ t)
    (hi:Integrable (fun t=>cauchy 1 t*φ (b t).re)) :
    LeastMajorant (f '' disk) (fun x=>φ x.re) (poissonCoord f b C φ) :=
  ⟨K.harmonic_integral _ _ C _ hf hb hcont hn hi,
    K.jensen_majorant _ _ C _ hf hb hcont hcv hn hi,
    fun H hH hmaj=>(K.fatou _ _ C _ H hf hb h0 hcont hn hH hmaj).2⟩

theorem poisson_iff (K:KnownHardyPoisson) {f b} (C:ConformalImage f)
    (hf:H1 f) (hb:HalfTrace f b) (h0:f 0=0) {φ:ℝ→ℝ} (hcont:Continuous φ)
    (hcv:ConvexOn ℝ univ φ) (hn:∀ t,0 ≤ φ t) :
    HarmonicMajorant (f '' disk) (fun x=>φ x.re) ↔
      Integrable (fun t=>cauchy 1 t*φ (b t).re) := by
  constructor
  · rintro ⟨H,hH,hmaj⟩
    exact (K.fatou _ _ C _ H hf hb h0 hcont hn hH hmaj).1
  · intro hi
    let L:=poisson_least K C hf hb h0 hcont hcv hn hi
    exact ⟨_,L.harmonic,L.majorizes⟩

def ψ (p C:ℝ) (Conf:ConformalImage (F p C)) : ℂ→ℝ :=
  poissonCoord (F p C) (boundary p C) Conf abs

theorem planar_least (K:KnownHardyPoisson) {p C:ℝ} (h:Good p C)
    (Conf:ConformalImage (F p C)) : LeastMajorant (D p C) absRe (ψ p C Conf) :=
  poisson_least K Conf (F_H1 h) (family_trace h) (F_zero p C)
    continuous_abs abs_convex abs_nonneg (K.abs_integrable _ _ (F_H1 h) (family_trace h))

theorem planar_log_threshold (K:KnownHardyPoisson) {p C:ℝ} (h:Good p C)
    (Conf:ConformalImage (F p C)) :
    HarmonicMajorant (D p C) logRe ↔ 2<p :=
  (poisson_iff K Conf (F_H1 h) (family_trace h) (F_zero p C) Phi_cont Phi_convex Phi_nonneg).trans
    (weighted_integrable_iff h)

/-- Direct norm majorant on the planar image, by composing the already
verified holomorphic majorant with the classical conformal inverse. -/
theorem planar_norm_majorant {p C:ℝ} (h:Good p C) (Conf:ConformalImage (F p C)) :
    HarmonicMajorant (D p C) norm := by
  refine ⟨fun x=>MajDisk p C (Conf.inv x),?_,?_⟩
  · have hh: DifferentiableOn ℂ (fun x=>MajHol p C (Conf.inv x)) (D p C):=
      (MajHol_diff h).comp Conf.hol_inv Conf.inv_maps
    have ha:=hh.analyticOnNhd Conf.op
    exact fun x hx=>(ha x hx).harmonicAt_re
  · intro x hx
    have hi:=Conf.inv_maps hx
    have hm:=F_norm_majorized h hi
    rwa [Conf.right_inv hx] at hm

#print axioms planar_log_threshold
#print axioms planar_least
#print axioms planar_norm_majorant
end Essen

import Defect
import Pick
import Mathlib.Analysis.Calculus.ContDiff.Deriv
open scoped ContDiff
open Set Filter Topology MeasureTheory
namespace GammaRatio
noncomputable section

/-- Actual Lebesgue Laplace integral on the open positive half-line. -/
def laplace (f:ℝ→ℝ) (x:ℝ) : ℝ := ∫ u in Ioi 0, Real.exp (-x*u)*f u

def BoundedNonnegative (f:ℝ→ℝ) : Prop := ContinuousOn f (Ici 0) ∧
  ∃ M:ℝ, 0≤M ∧ ∀ u≥0, 0≤f u ∧ f u≤M

/-- Standard Laplace calculus for bounded continuous nonnegative kernels, and
classical Laplace–Stieltjes representation for an increasing kernel of linear growth.
No gamma-specific defect assumption occurs in these inputs. -/
structure LaplaceTheory : Prop where
  cm : ∀ f, BoundedNonnegative f → CM (laplace f)
  positive : ∀ f, BoundedNonnegative f → (∀ u>0, 0<f u) → ∀ x>0, 0<laplace f x
  diff : ∀ f, BoundedNonnegative f → ∀ x>0,
    HasDerivAt (laplace f) (-laplace (fun u=>u*f u) x) x
  one_sub : ∀ f, BoundedNonnegative f → (∀ u≥0,f u≤1) → ∀ x>0,
    laplace (fun u=>1-f u) x=1/x-laplace f x
  conv_sub : ∀ f, BoundedNonnegative f → ∀ x>0,
    laplace (fun u=>u*f u-convolution f u) x = laplace (fun u=>u*f u) x - (laplace f x)^2
  increasing_cm : ∀ f:ℝ→ℝ, MonotoneOn f (Ici 0) → f 0=0 →
    (∀ u≥0,0≤f u ∧ f u≤u) → CM (fun x=>x*laplace f x)

/-- Established class properties, SSV 2012 Theorems 1.4, 3.2, 6.2 and Proposition 3.6 and
logarithmic complete monotonicity criterion (QGC 2006 Proposition 1).
The ratio monotonicity is the immediate Lévy–Khintchine consequence
f(x)/x = α/x+β+∫(∫₀ᵗ exp(-xs) ds)dμ(t). -/
structure ClassesTheory : Prop where
  cm_mul : ∀ f g, CM f → CM g → CM (fun x=>f x*g x)
  logcm : ∀ f:ℝ→ℝ, ContDiffOn ℝ ∞ f (Ioi 0) → (∀ x>0,0<f x) → CM (fun x=> -deriv (fun y=>Real.log (f y)) x) → CM f
  bf_pow : ∀ f:ℝ→ℝ, BF f → ∀ a:ℝ, 0<a → a≤1 → BF (fun x=>f x^a)
  cbf_bf : ∀ f, CBF f → BF f
  bf_ratio_anti : ∀ f, BF f → AntitoneOn (fun x=>f x/x) (Ioi 0)

/-- Classical Gamma facts: holomorphic regularity on positive reals, the
usual asymptotic ratio (DLMF 5.11.12), digamma recurrence (DLMF 5.5.2)
and integral (QGC Lemma 2/Eq.17); the established first-order bound for h>1
is CMZ 2012 Lemma 2, cited therein from Elezović–Giordano–Pečarić. -/
structure GammaTheory : Prop where
  smooth : ContDiffOn ℝ ∞ Real.Gamma (Ioi 0)
  ratio_top : ∀ h:ℝ, 0<h → Tendsto (fun x:ℝ=>ratio h x/x^h) atTop (𝓝 1)
  psi_rec : ∀ x:ℝ, 0<x → psi (x+1)=psi x+1/x
  omega_laplace : ∀ h x:ℝ, 0<h → 0<x → omega h x=laplace (q h) x
  P_gt_one : ∀ h x:ℝ, 1<h → 0<x → 1<P h x

lemma q_bounded {h:ℝ} (hh:1≤h) : BoundedNonnegative (q h) :=
  ⟨q_cont (by linarith),1,zero_le_one,fun u hu=>⟨(q_pos (by linarith) hu).le,q_le_one hh hu⟩⟩
lemma one_sub_q_bounded {h:ℝ} (hh:1≤h) : BoundedNonnegative (fun u=>1-q h u) :=
  ⟨continuousOn_const.sub (q_cont (by linarith)),1,zero_le_one,
    fun u hu=>⟨sub_nonneg.mpr (q_le_one hh hu),sub_le_self _ (q_pos (by linarith) hu).le⟩⟩

lemma laplace_congr {f g:ℝ→ℝ} (he:∀ u>0,f u=g u) (x:ℝ) : laplace f x=laplace g x := by
  unfold laplace
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change Real.exp (-x*u)*f u=Real.exp (-x*u)*g u
  rw [he u hu]
lemma A_laplace (lp:LaplaceTheory) {h x:ℝ} (hh:1≤h) (hx:0<x) :
    laplace (A h) x=laplace (fun u=>u*q h u) x-(laplace (q h) x)^2 := by
  rw [laplace_congr (fun u hu=>A_identity (show 0<h by linarith) hu.le) x]
  exact lp.conv_sub (q h) (q_bounded hh) x hx

lemma cm_congr {f g:ℝ→ℝ} (hf:CM f) (he:∀ x>0,g x=f x) : CM g := by
  have heq : EqOn g f (Ioi 0) := fun x hx=>he x hx
  refine ⟨hf.1.congr heq,fun n x hx=>?_⟩
  rw [heq.iteratedDeriv_of_isOpen isOpen_Ioi n hx]
  exact hf.2 n x hx
lemma bf_congr {f g:ℝ→ℝ} (hf:BF f) (he:∀ x>0,g x=f x) : BF g := by
  have heq : EqOn g f (Ioi 0) := fun x hx=>he x hx
  refine ⟨fun x hx=>he x hx ▸ hf.1 x hx,hf.2.1.congr heq,?_⟩
  apply cm_congr hf.2.2
  intro x hx
  have ev : g=ᶠ[𝓝 x] f := by filter_upwards [Ioi_mem_nhds hx] with y hy; exact he y hy
  exact ev.deriv_eq
lemma cbf_congr {f g:ℝ→ℝ} (hf:CBF f) (he:∀ x>0,g x=f x) : CBF g := by
  obtain ⟨hpos,F,hF,hreal,hI⟩:=hf
  exact ⟨fun x hx=>he x hx ▸ hpos x hx,F,hF,fun x hx=>by rw [he x hx];exact hreal x hx,hI⟩
lemma cm_const {c:ℝ} (hc:0≤c) : CM (fun _=>c) := by
  refine ⟨contDiffOn_const,fun n x hx=>?_⟩
  cases n with
  | zero => simpa [iteratedDeriv_zero] using hc
  | succ n => simp [iteratedDeriv_const]
lemma cm_antitone {f:ℝ→ℝ} (hf:CM f) : AntitoneOn f (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) hf.1.continuousOn
  · rw [interior_Ioi]
    exact hf.1.differentiableOn (by simp)
  · rw [interior_Ioi]; intro x hx
    have hs := hf.2 1 x hx
    simpa [iteratedDeriv_one] using hs
lemma cm_of_negative_deriv {f:ℝ→ℝ} (hs:ContDiffOn ℝ ∞ f (Ioi 0))
    (hpos:∀ x>0,0≤f x) (hd:CM (fun x=> -deriv f x)) : CM f := by
  refine ⟨hs,fun n x hx=>?_⟩
  cases n with
  | zero => simpa [iteratedDeriv_zero] using hpos x hx
  | succ n =>
    have hp := hd.2 n x hx
    rw [iteratedDeriv_succ',pow_succ]
    change 0≤(-1:ℝ)^n*iteratedDeriv n (-deriv f) x at hp
    rw [iteratedDeriv_neg] at hp
    linarith

lemma R_smooth (gp:GammaTheory) {h:ℝ} (hh:0<h) (a:ℝ) : ContDiffOn ℝ ∞ (R h a) (Ioi 0) := by
  unfold R ratio
  apply ContDiffOn.rpow_const_of_ne
  · exact (gp.smooth.comp (contDiffOn_id.add contDiffOn_const) (fun x hx=>show x+h>0 by linarith [show 0<x from hx])).div gp.smooth
      (fun x hx=>(Real.Gamma_pos_of_pos hx).ne')
  · intro x hx; exact (ratio_pos hh hx).ne'
lemma psi_cont (gp:GammaTheory) : ContinuousOn psi (Ioi 0) := by
  exact (gp.smooth.deriv_of_isOpen (m:=∞) isOpen_Ioi (by simp)).continuousOn.div gp.smooth.continuousOn
    (fun x hx=>(Real.Gamma_pos_of_pos hx).ne')

lemma logGamma_deriv {x:ℝ} (hx:0<x) : HasDerivAt (fun x=>Real.log (Real.Gamma x)) (psi x) x :=
  (gamma_diff hx).hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne'

lemma R_hasDeriv {h x:ℝ} (hh:0<h) (a:ℝ) (hx:0<x) :
    HasDerivAt (R h a) (R h a x*a*(psi (x+h)-psi x)) x := by
  have hd := (((logGamma_deriv (show 0<x+h by linarith)).comp x ((hasDerivAt_id x).add_const h)).sub
    (logGamma_deriv hx)).const_mul a
  have he := (Real.hasDerivAt_exp (a*(Real.log (Real.Gamma (x+h))-Real.log (Real.Gamma x)))).comp x hd
  have hre (y:ℝ) (hy:0<y) : R h a y = Real.exp (a*(Real.log (Real.Gamma (y+h))-Real.log (Real.Gamma y))) := by
    unfold R
    rw [Real.rpow_def_of_pos (ratio_pos hh hy),ratio,Real.log_div
      (Real.Gamma_pos_of_pos (by linarith : 0<y+h)).ne' (Real.Gamma_pos_of_pos hy).ne',mul_comm]
  have he' : HasDerivAt (fun y=>Real.exp (a*(Real.log (Real.Gamma (y+h))-Real.log (Real.Gamma y))))
      (R h a x*a*(psi (x+h)-psi x)) x := by
    rw [hre x hx]
    convert he using 1 <;> first | rfl | (simp [Function.comp_def,Pi.sub_apply,id_eq] <;> ring)
  apply he'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact hre y hy

lemma G_hasDeriv (gp:GammaTheory) {h x:ℝ} (hh:0<h) (hx:0<x) :
    HasDerivAt (G h) (G h x*laplace (q h) x) x := by
  have hd := R_hasDeriv hh (1/h) hx
  change HasDerivAt (G h) (G h x*(1/h)*(psi (x+h)-psi x)) x at hd
  rw [← gp.omega_laplace h x hh hx,omega]
  convert hd using 1
  ring
lemma P_formula (gp:GammaTheory) {h x:ℝ} (hh:0<h) (hx:0<x) : P h x=G h x*omega h x := by
  unfold P
  rw [(G_hasDeriv gp hh hx).deriv,gp.omega_laplace h x hh hx]

end
end GammaRatio

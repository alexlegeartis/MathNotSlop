import Calibration
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal Interval

namespace DLS
noncomputable section
set_option maxHeartbeats 1500000

def Vanishes (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ R : ℝ, 0<R ∧ ∀ x : ℝ, R≤|x| → |f x|≤ε
def Density (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ (∫ x, f x)=1 ∧ ∀ x, 0<f x
def logf (f : ℝ→ℝ) (x : ℝ) : ℝ := Real.log (f x)
lemma log_cont {f : ℝ→ℝ} (hc : Continuous f) (hp : ∀ x, 0<f x) : Continuous (logf f) :=
  hc.log (fun x => (hp x).ne')
lemma vanishing_proper_log {f : ℝ→ℝ} (hp : ∀ x, 0<f x) (hv : Vanishes f) : ProperNeg (logf f) := by
  intro c
  obtain ⟨R,hR,ht⟩ := hv (Real.exp c) (Real.exp_pos _)
  refine ⟨R,hR,?_⟩
  intro x hx
  have H := ht x hx
  rw [abs_of_pos (hp x)] at H
  exact (Real.log_le_iff_le_exp (hp x)).2 H
lemma exp_affine_positive {F g : ℝ→ℝ} (hF : BddAboveFun F) (hg : ∀ x, 0<g x)
    (hi : IntegrableOn g (Ioi (0:ℝ))) {c A : ℝ}
    (h : ∀ x, logf g x=A+c*F x) : 0<c := by
  by_contra! hcn
  obtain ⟨M,hM⟩ := hF
  let L := Real.exp (A+c*M)
  have hL : 0<L := Real.exp_pos _
  have hl (x : ℝ) : L≤g x := by
    rw [← Real.exp_log (hg x)]
    apply Real.exp_le_exp.mpr
    change A+c*M ≤ logf g x
    rw [h]; nlinarith [mul_le_mul_of_nonpos_left (hM x) hcn]
  have hInt : Integrable (fun _ : ℝ=>L) (volume.restrict (Ioi 0)) :=
    hi.mono' aestronglyMeasurable_const (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs,abs_of_pos hL]; exact hl x))
  rcases integrable_const_iff.mp hInt with h0|hfin
  · exact hL.ne' h0
  · have hh := hfin.measure_univ_lt_top
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioi] at hh
    exact (lt_irrefl ∞ hh)
lemma affine_to_power {f g : ℝ→ℝ} (hf : ∀ x, 0<f x) (hg : ∀ x, 0<g x)
    {c A : ℝ} (h : ∀ x, logf g x=A+c*logf f x) :
    ∀ x, g x=Real.exp A*(f x)^c := by
  intro x
  rw [← Real.exp_log (hg x)]
  change Real.exp (logf g x) = _
  rw [h,Real.exp_add,Real.rpow_def_of_pos (hf x)]
  unfold logf; rw [mul_comm c]

def logLik {n : ℕ} (f : ℝ→ℝ) (x : Fin (n+1)→ℝ) (t : ℝ) : ℝ :=
  ∑ i, logf f (x i-t)
def GoodLocation {n : ℕ} (f g : ℝ→ℝ) (x : Fin (n+1)→ℝ) : Prop :=
  ∃ t, MaxAt (logLik f x) t ∧ MaxAt (logLik g x) t
def CommonLocation (f g : ℝ→ℝ) : Prop := ∀ n : ℕ, ∀ x : Fin (n+1)→ℝ, GoodLocation f g x
def SameLocation (f g : ℝ→ℝ) : Prop :=
  ∀ n : ℕ, ∀ x : Fin (n+1)→ℝ, ∀ t, MaxAt (logLik f x) t ↔ MaxAt (logLik g x) t
lemma loc_to_common {f g : ℝ→ℝ} (h : CommonLocation f g) : CommonAll
    (fun _ : Fin 1 => logf f) (fun _ : Fin 1 => logf g) := by
  intro n s
  obtain ⟨t,htf,htg⟩ := h n (fun i => (s i).2)
  refine ⟨-t,?_ ,?_⟩
  · intro v
    unfold empiricalLog empirical
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa [logLik,sub_neg_eq_add,sub_eq_add_neg] using htf (-v)
  · intro v
    unfold empiricalLog empirical
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa [logLik,sub_neg_eq_add,sub_eq_add_neg] using htg (-v)
theorem location_characterization (f g : ℝ→ℝ) (hf : Density f) (hg : Density g)
    (hcf : Continuous f) (hcg : Continuous g) (hv : Vanishes f)
    (hE : CompactEmpiricalApprox 1) (hm : CommonLocation f g) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ x, g x=C*(f x)^c := by
  have hp := vanishing_proper_log hf.2.2 hv
  obtain ⟨c,d,h⟩ := continuous_family_affine (0:Fin 1) (F:=fun _ => logf f) (G:=fun _ =>logf g)
    (fun _=>log_cont hcf hf.2.2) (fun _=>log_cont hcg hg.2.2) (fun _=>hp) hE (loc_to_common hm)
  have hD (x : ℝ) : logf g x=d 0+c*logf f x := h 0 x
  have hc := exp_affine_positive (proper_bdd (log_cont hcf hf.2.2) hp) hg.2.2 hg.1.integrableOn hD
  exact ⟨Real.exp (d 0),c,Real.exp_pos _,hc,affine_to_power hf.2.2 hg.2.2 hD⟩
lemma loc_log_affine {f g : ℝ→ℝ} {C c : ℝ} (hC : 0<C) (hf : ∀ x, 0<f x)
    (hpow : ∀ x, g x=C*(f x)^c) :
    ∀ x, logf g x=Real.log C+c*logf f x := by
  intro x
  unfold logf
  rw [hpow,Real.log_mul hC.ne' (Real.rpow_pos_of_pos (hf x) _).ne',Real.log_rpow (hf x)]
theorem location_power_converse {f g : ℝ→ℝ} {C c : ℝ} (hC : 0<C) (hc : 0<c)
    (hf : ∀ x, 0<f x) (hpow : ∀ x, g x=C*(f x)^c) : SameLocation f g := by
  have h := loc_log_affine hC hf hpow
  intro n x t
  have H (s : ℝ) : logLik g x s=(n+1:ℝ)*Real.log C+c*logLik f x s := by
    unfold logLik; simp_rw [h,Finset.sum_add_distrib,← Finset.mul_sum]; simp [mul_comm]
  constructor <;> intro hm s
  · rw [H,H]; gcongr; exact hm s
  · have hh := hm s
    rw [H,H] at hh
    linarith [(le_of_mul_le_mul_left (show c*logLik f x s≤c*logLik f x t by linarith) hc)]

/-- The competing scale likelihood uses the source convention θ f(θx). -/
def scaleLik {n : ℕ} (f : ℝ→ℝ) (x : Fin (n+1)→ℝ) (θ : ℝ) : ℝ :=
  ∑ i, Real.log (θ*f (θ*x i))
def Supported {k n : ℕ} (σ : Fin k→ℝ) (x : Fin (n+1)→ℝ) : Prop :=
  ∀ i, ∃ j : Fin k, ∃ z : ℝ, x i=σ j*Real.exp z
def CommonScale {k : ℕ} (σ : Fin k→ℝ) (f g : ℝ→ℝ) : Prop :=
  ∀ n : ℕ, ∀ x : Fin (n+1)→ℝ, Supported σ x →
    ∃ θ>0, ∀ q>0, scaleLik f x q≤scaleLik f x θ ∧ scaleLik g x q≤scaleLik g x θ
def SignDensity {k : ℕ} (σ : Fin k→ℝ) (f : ℝ→ℝ) (i : Fin k) (z : ℝ) : ℝ :=
  Real.exp z*f (σ i*Real.exp z)
lemma scale_likelihood_identity {k n : ℕ} (σ : Fin k→ℝ) (f : ℝ→ℝ)
    (hf : ∀ i z, 0<f (σ i*Real.exp z)) (s : Fin (n+1)→Data k) (t : ℝ) :
    scaleLik f (fun i => σ (s i).1*Real.exp (s i).2) (Real.exp t) =
      (∑ i, logf (SignDensity σ f (s i).1) ((s i).2+t)) - ∑ i, (s i).2 := by
  unfold scaleLik logf SignDensity
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have e : Real.exp t*(σ (s i).1*Real.exp (s i).2)=σ (s i).1*Real.exp ((s i).2+t) := by rw [Real.exp_add]; ring
  rw [e,Real.log_mul (Real.exp_pos _).ne' (hf _ _).ne',Real.log_mul (Real.exp_pos _).ne' (hf _ _).ne',Real.log_exp,Real.log_exp]
  ring
lemma scale_to_common {k : ℕ} (σ : Fin k→ℝ) (f g : ℝ→ℝ)
    (hf : ∀ i z, 0<f (σ i*Real.exp z)) (hg : ∀ i z, 0<g (σ i*Real.exp z))
    (hm : CommonScale σ f g) :
    CommonAll (fun i=>logf (SignDensity σ f i)) (fun i=>logf (SignDensity σ g i)) := by
  intro n s
  obtain ⟨θ,hθ,h⟩ := hm n (fun i=>σ (s i).1*Real.exp (s i).2)
    (fun i=>⟨(s i).1,(s i).2,rfl⟩)
  refine ⟨Real.log θ,?_ ,?_⟩
  all_goals
    intro t
    have H := h (Real.exp t) (Real.exp_pos _)
    have hθ' : Real.exp (Real.log θ)=θ := Real.exp_log hθ
    rw [← hθ',scale_likelihood_identity σ f hf,scale_likelihood_identity σ f hf,
      scale_likelihood_identity σ g hg,scale_likelihood_identity σ g hg] at H
    unfold empiricalLog empirical
    apply div_le_div_of_nonneg_right _ (by positivity)
    first | linarith [H.1] | linarith [H.2]
lemma sign_integrable_tail {k : ℕ} {σ : Fin k→ℝ} (f : ℝ→ℝ) (hi : Integrable f)
    (i : Fin k) (hσ : σ i≠0) : IntegrableOn (SignDensity σ f i) (Ioi (0:ℝ)) := by
  have H := (integrableOn_comp_exp_Ioi (fun x => f (σ i*x)) 0).2
    ((hi.comp_mul_left' hσ).integrableOn)
  change IntegrableOn (fun x => Real.exp x*f (σ i*Real.exp x)) (Ioi (0:ℝ))
  simpa [smul_eq_mul] using H
theorem scale_characterization {k : ℕ} (i0 : Fin k) (σ : Fin k→ℝ) (f g : ℝ→ℝ)
    (hσ : ∀ i, |σ i|=1) (hgf : Integrable g)
    (hf : ∀ i z, 0<f (σ i*Real.exp z)) (hg : ∀ i z, 0<g (σ i*Real.exp z))
    (hcf : ∀ i, Continuous (SignDensity σ f i)) (hcg : ∀ i, Continuous (SignDensity σ g i))
    (hv : ∀ i, Vanishes (SignDensity σ f i)) (hE : CompactEmpiricalApprox k)
    (hm : CommonScale σ f g) :
    ∃ c : ℝ, 0<c ∧ ∃ C : Fin k→ℝ, (∀ i, 0<C i) ∧ ∀ i z,
      g (σ i*Real.exp z)=C i*|σ i*Real.exp z|^(c-1)*(f (σ i*Real.exp z))^c := by
  have pf (i : Fin k) (z : ℝ) : 0<SignDensity σ f i z := mul_pos (Real.exp_pos _) (hf i z)
  have pg (i : Fin k) (z : ℝ) : 0<SignDensity σ g i z := mul_pos (Real.exp_pos _) (hg i z)
  have hp i := vanishing_proper_log (pf i) (hv i)
  obtain ⟨c,d,h⟩ := continuous_family_affine i0
    (fun i=>log_cont (hcf i) (pf i)) (fun i=>log_cont (hcg i) (pg i)) hp hE (scale_to_common σ f g hf hg hm)
  have hs0 : σ i0≠0 := by intro e; have h := hσ i0; simp [e] at h
  have hc := exp_affine_positive (proper_bdd (log_cont (hcf i0) (pf i0)) (hp i0)) (pg i0)
    (sign_integrable_tail g hgf i0 hs0) (h i0)
  refine ⟨c,hc,fun i => Real.exp (d i),fun _=>Real.exp_pos _,?_⟩
  intro i z
  have e := h i z
  unfold logf SignDensity at e
  rw [Real.log_mul (Real.exp_pos _).ne' (hg _ _).ne',Real.log_mul (Real.exp_pos _).ne' (hf _ _).ne',Real.log_exp] at e
  rw [abs_mul,hσ,abs_of_pos (Real.exp_pos _),one_mul,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.rpow_def_of_pos (hf _ _)]
  rw [← Real.exp_add,← Real.exp_add]
  rw [← Real.exp_log (hg i z)]
  congr 1; linarith

def studentLog (ν K x : ℝ) : ℝ := K-((ν+1)/2)*Real.log (1+x^2/ν)
lemma student_scaled_log {ν K a : ℝ} (hν : 0<ν) (ha : a^2=ν) (x : ℝ) :
    studentLog ν K (a*x)=K+((ν+1)/2)*ell x := by
  unfold studentLog ell
  have e : (a*x)^2/ν=x^2 := by rw [mul_pow,ha]; field_simp [hν.ne']
  rw [e]; ring
lemma student_rescale {ν K : ℝ} (hν : 0<ν) (G : ℝ→ℝ)
    (hm : CommonFive (studentLog ν K) G) :
    CommonFive ell (fun x => G (Real.sqrt ν*x)) := by
  let a := Real.sqrt ν
  have ha : 0<a := Real.sqrt_pos.2 hν
  have ha2 : a^2=ν := Real.sq_sqrt hν.le
  intro x y z u v
  obtain ⟨s,hs⟩ := hm (a*x) (a*y) (a*z) (a*u) (a*v)
  refine ⟨s/a,?_⟩
  have e (x : ℝ) : a*x-s=a*(x-s/a) := by field_simp [ha.ne'] <;> ring
  intro t
  have H := hs (a*t)
  simp_rw [show ∀ x : ℝ, a*x-a*t=a*(x-t) by intro x; ring,e,student_scaled_log hν ha2] at H
  constructor
  · apply le_of_not_gt
    intro hbad
    have Hpos := mul_pos (show 0<(ν+1)/2 by positivity) (sub_pos.mpr hbad)
    nlinarith [H.1, Hpos]
  · exact H.2
lemma ell_bdd : BddAboveFun ell := by
  refine ⟨0,fun x=>?_⟩
  unfold ell
  exact neg_nonpos.mpr (Real.log_nonneg (by linarith [sq_nonneg x]))
theorem student_density_characterization {ν K : ℝ} (hν : 0<ν) (g : ℝ→ℝ)
    (hg : Density g) (hd : Differentiable ℝ g) (hc : Continuous (deriv g))
    (hm : CommonFive (studentLog ν K) (logf g)) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ x, g x=C*(Real.exp (studentLog ν K x))^c := by
  let a := Real.sqrt ν
  have ha : 0<a := Real.sqrt_pos.2 hν
  have ha2 : a^2=ν := Real.sq_sqrt hν.le
  let G : ℝ→ℝ := fun x => Real.log (g (a*x))
  have dg (x : ℝ) : HasDerivAt G (deriv g (a*x)*a/g (a*x)) x := by
    simpa [G,Function.comp_def] using (((hd (a*x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul a)).log (hg.2.2 _).ne')
  have dG : Differentiable ℝ G := fun x => (dg x).differentiableAt
  have cG : Continuous (deriv G) := by
    rw [show deriv G = fun x=>deriv g (a*x)*a/g (a*x) from funext fun x=>(dg x).deriv]
    exact ((hc.comp (continuous_const.mul continuous_id)).mul continuous_const).div
      (hd.continuous.comp (continuous_const.mul continuous_id)) (fun x=>(hg.2.2 _).ne')
  obtain ⟨c,A,h⟩ := student_log_affine G dG cG (student_rescale hν (logf g) hm)
  have hcpos : 0<c := exp_affine_positive ell_bdd (fun x=>hg.2.2 (a*x))
    ((hg.1.comp_mul_left' ha.ne').integrableOn) h
  let p := c/((ν+1)/2)
  have hp : 0<p := by dsimp [p]; positivity
  refine ⟨Real.exp (A-p*K),p,Real.exp_pos _,hp,?_⟩
  intro x
  have e := h (x/a)
  have ex : a*(x/a)=x := by field_simp [ha.ne']
  have he := student_scaled_log (K:=K) hν ha2 (x/a)
  rw [ex] at he
  dsimp [G] at e
  rw [ex] at e
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← Real.exp_add,← Real.exp_log (hg.2.2 x)]
  congr 1
  dsimp [p]
  rw [he,e]
  field_simp [show (ν+1)/2 ≠ 0 by positivity]
  <;> ring

#print axioms location_characterization
#print axioms location_power_converse
#print axioms scale_characterization
#print axioms student_density_characterization
end
end DLS

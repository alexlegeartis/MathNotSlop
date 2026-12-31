import Classification
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ST
open Set Filter
open scoped Topology
noncomputable section

def kpow (p : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  (N n)^p * Real.exp (-(N n)^2*t)
def K (p : ℕ) (t : ℝ) : ℝ := ∑' n, kpow p t n

theorem kpow_pos (p : ℕ) (t : ℝ) (n : ℕ) : 0<kpow p t n :=
  mul_pos (pow_pos (N_pos n) _) (Real.exp_pos _)

theorem kpow_summable (p : ℕ) {t : ℝ} (ht : 0<t) : Summable (kpow p t) := by
  let r := Real.exp (-t)
  have hr : ‖r‖<1 := by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hs := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) p hr
  apply Summable.of_nonneg_of_le (fun n => (kpow_pos p t n).le) _ ((summable_nat_add_iff 1).2 hs)
  intro n
  unfold kpow
  rw [Nat.cast_add,Nat.cast_one]
  change (N n)^p*Real.exp (-(N n)^2*t)≤(N n)^p*r^(n+1)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (N_pos n).le _)
  rw [show r^(n+1)=Real.exp (-(N n)*t) by
     dsimp [r,N]; rw [← Real.exp_nat_mul]; push_cast; congr 1; ring]
  apply Real.exp_le_exp.mpr
  have h := mul_nonneg (mul_nonneg (N_pos n).le (sub_nonneg.mpr (N_one_le n))) ht.le
  nlinarith

theorem K_pos (p : ℕ) {t : ℝ} (ht : 0<t) : 0<K p t :=
  (kpow_summable p ht).tsum_pos (fun n=>(kpow_pos p t n).le) 0 (kpow_pos p t 0)

theorem kpow_hasDeriv (p n : ℕ) (t : ℝ) :
    HasDerivAt (fun t=>kpow p t n) (-kpow (p+2) t n) t := by
  have h := (((hasDerivAt_id t).const_mul (-(N n)^2)).exp).const_mul ((N n)^p)
  change HasDerivAt (fun u=> (N n)^p * Real.exp (-(N n)^2*u))
    ((N n)^p*(Real.exp (-(N n)^2*t)* (-(N n)^2*1))) t at h
  have he : (N n)^p*(Real.exp (-(N n)^2*t)* (-(N n)^2*1)) = -kpow (p+2) t n := by
    unfold kpow
    rw [pow_add]
    ring
  rw [he] at h
  exact h

/-- All orders used in A'' and log A'' are justified by locally uniformly
summable derivative bounds, not a differentiation oracle. -/
theorem K_hasDeriv (p : ℕ) {t : ℝ} (ht : 0<t) : HasDerivAt (K p) (-K (p+2) t) t := by
  let b := t/2
  have hb : 0<b := by dsimp [b]; linarith
  have hbt : t∈Ioi b := by change b<t; dsimp [b]; linarith
  have hbound (n : ℕ) (y : ℝ) (hy : y∈Ioi b) : ‖-kpow (p+2) y n‖≤kpow (p+2) b n := by
    rw [norm_neg,Real.norm_of_nonneg (kpow_pos (p+2) y n).le]
    unfold kpow
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (N_pos n).le _)
    apply Real.exp_le_exp.mpr
    change b<y at hy
    nlinarith [mul_nonneg (sq_nonneg (N n)) (sub_nonneg.mpr hy.le)]
  have hh := hasDerivAt_tsum_of_isPreconnected (g:=fun n y=>kpow p y n)
    (g':=fun n y=>-kpow (p+2) y n)
    (kpow_summable (p+2) hb) isOpen_Ioi isPreconnected_Ioi
    (fun n y _=>kpow_hasDeriv p n y) hbound hbt (kpow_summable p ht) hbt
  rw [tsum_neg] at hh
  exact hh

theorem A_eq_K (t : ℝ) : A t=2*t*K 1 t := by
  unfold A K kterm kpow
  simp only [pow_one]

def A1 (t : ℝ) : ℝ := 2*K 1 t-2*t*K 3 t
def A2 (t : ℝ) : ℝ := 2*t*K 5 t-4*K 3 t

theorem A_hasDeriv {t : ℝ} (ht : 0<t) : HasDerivAt A (A1 t) t := by
  have h := ((hasDerivAt_id t).const_mul 2).mul (K_hasDeriv 1 ht)
  change HasDerivAt (fun y=>2*y*K 1 y) (2*1*K 1 t+2*t*(-K 3 t)) t at h
  have e : 2*1*K 1 t+2*t*(-K 3 t)=A1 t := by unfold A1; ring
  rw [e,← show A = (fun y=>2*y*K 1 y) from funext A_eq_K] at h
  exact h

theorem A1_hasDeriv {t : ℝ} (ht : 0<t) : HasDerivAt A1 (A2 t) t := by
  have h := ((K_hasDeriv 1 ht).const_mul 2).sub (((hasDerivAt_id t).const_mul 2).mul (K_hasDeriv 3 ht))
  change HasDerivAt A1 (2*(-K 3 t)-(2*1*K 3 t+2*t*(-K 5 t))) t at h
  have e : 2*(-K 3 t)-(2*1*K 3 t+2*t*(-K 5 t))=A2 t := by unfold A2; ring
  rwa [e] at h

theorem A_deriv {t : ℝ} (ht : 0<t) : deriv A t=A1 t := (A_hasDeriv ht).deriv

theorem A_deriv2 {t : ℝ} (ht : 0<t) : deriv (deriv A) t=A2 t := by
  apply HasDerivAt.deriv
  apply (A1_hasDeriv ht).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with y hy
  exact A_deriv hy

def logA (t : ℝ) : ℝ := Real.log (A t)
def curvature (t : ℝ) : ℝ := A2 t/A t-(A1 t/A t)^2

theorem logA_deriv {t : ℝ} (ht : 0<t) : deriv logA t=A1 t/A t :=
  ((A_hasDeriv ht).log (A_pos ht).ne').deriv

theorem logA_deriv2 {t : ℝ} (ht : 0<t) : deriv (deriv logA) t=curvature t := by
  have h := (A1_hasDeriv ht).div (A_hasDeriv ht) (A_pos ht).ne'
  have he : HasDerivAt (deriv logA) ((A2 t*A t-A1 t*A1 t)/(A t)^2) t := by
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact logA_deriv hy
  rw [he.deriv]
  unfold curvature
  field_simp [(A_pos ht).ne']

theorem curvature_small_of_A2 {t : ℝ} (ht : 0<t) (h : A2 t<0) :
    curvature t<0 := by
  unfold curvature
  exact sub_neg_of_lt (lt_of_lt_of_le (div_neg_of_neg_of_pos h (A_pos ht)) (sq_nonneg _))

/-- The actual second logarithmic derivative, rewritten as the variance
of n² under weights n exp(-tn²) minus 1/t². -/
theorem curvature_formula {t : ℝ} (ht : 0<t) :
    curvature t = -1/t^2 + K 5 t/K 1 t-(K 3 t/K 1 t)^2 := by
  unfold curvature A2 A1
  rw [A_eq_K]
  field_simp [ht.ne',(K_pos 1 ht).ne']
  ring

theorem curvature_bound {t : ℝ} (ht : 0<t) :
    curvature t ≤ -1/t^2+(K 5 t-2*K 3 t+K 1 t)/K 1 t := by
  rw [curvature_formula ht]
  have h := sq_nonneg (K 3 t/K 1 t-1)
  have he : (K 5 t-2*K 3 t+K 1 t)/K 1 t = K 5 t/K 1 t-2*(K 3 t/K 1 t)+1 := by
    field_simp [(K_pos 1 ht).ne']
  rw [he]
  nlinarith

theorem A2_tsum {t : ℝ} (ht : 0<t) :
    A2 t = 2*∑' n, (N n)^3*(t*(N n)^2-2)*Real.exp (-(N n)^2*t) := by
  unfold A2 K
  rw [← tsum_mul_left,← tsum_mul_left,
    ← ((kpow_summable 5 ht).mul_left (2*t)).tsum_sub ((kpow_summable 3 ht).mul_left 4)]
  rw [← tsum_mul_left]
  congr 1
  funext n
  unfold kpow
  ring

theorem strict_log_concavity (h : ∀ t>0, curvature t<0) : StrictConcaveOn ℝ U (Real.log ∘ A) := by
  change StrictConcaveOn ℝ U logA
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioi _)
  · exact A_cont.log (fun t ht=>(A_pos ht).ne')
  · intro t ht
    change deriv (deriv logA) t<0
    rw [logA_deriv2 ht]
    exact h t ht

end
end ST

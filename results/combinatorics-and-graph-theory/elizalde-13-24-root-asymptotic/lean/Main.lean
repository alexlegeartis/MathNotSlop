import UpperAsym
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 260000
noncomputable section
open Function Filter Asymptotics
open scoped Topology
namespace Elizalde

/-- The precise quantitative logarithmic asymptotic in the note, for
the actual 13–24 avoidance count A. Its two inputs are exactly the
already-published weak-order rank count and oriented disjoint pair
bound, not any assertion about A. Both novel lower and upper
combinatorial constructions and the analytic optimization are checked. -/
theorem logarithmic_error (W:WeakPrior)(P:PairPrior):
    ∃ C:ℝ,0≤C ∧ ∀ᶠ n:ℕ in atTop,
      |Real.log (A n:ℝ)-baseTerm n|≤C*errTerm n:=by
  obtain ⟨C₁,hC₁,hlo⟩:=lower_log_bound W
  obtain ⟨C₂,hC₂,hhi⟩:=upper_log_bound P
  refine ⟨C₁+C₂,by positivity,?_⟩
  filter_upwards [hlo,hhi,eventually_log_data 0] with n hl hh hd
  have he:=err_nonneg hd.2.1 hd.2.2.1
  apply abs_le.mpr
  constructor
  · have h:=mul_nonneg hC₂ he
    linarith
  · have h:=mul_nonneg hC₁ he
    linarith

theorem logarithmic_asymptotic (W:WeakPrior)(P:PairPrior):
    (fun n:ℕ=>Real.log (A n:ℝ)-baseTerm n)=O[atTop]errTerm:=by
  obtain ⟨C,hC,h⟩:=logarithmic_error W P
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [h,eventually_log_data 0] with n hn hd
  have he:=err_nonneg hd.2.1 hd.2.2.1
  simpa [Real.norm_eq_abs,abs_of_nonneg he] using hn

def residual (n:ℕ):ℝ:=(Real.log (A n:ℝ)-baseTerm n)/(n:ℝ)

lemma residual_tendsto (W:WeakPrior)(P:PairPrior):
    Tendsto residual atTop (𝓝 0):=by
  obtain ⟨C,hC,h⟩:=logarithmic_error W P
  have hbound:∀ᶠ n:ℕ in atTop,|residual n|≤C*(Real.log (Real.log (n:ℝ))/Real.log (n:ℝ)):=by
    filter_upwards [h,eventually_log_data 0] with n hn hd
    have hnR:0<(n:ℝ):=by exact_mod_cast hd.1
    have hL:0<Real.log (n:ℝ):=by linarith [hd.2.1]
    unfold residual
    rw [abs_div,abs_of_pos hnR]
    calc
      _≤C*errTerm n/(n:ℝ):=div_le_div_of_nonneg_right hn hnR.le
      _=_:=by unfold errTerm; field_simp [hnR.ne',hL.ne']
  have hu:Tendsto (fun n:ℕ=>C*(Real.log (Real.log (n:ℝ))/Real.log (n:ℝ))) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=C)).mul log_log_small
  have hl:Tendsto (fun n:ℕ=>-(C*(Real.log (Real.log (n:ℝ))/Real.log (n:ℝ)))) atTop (𝓝 0):=by simpa using hu.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hbound.mono (fun n hn=>(abs_le.mp hn).1)) (hbound.mono (fun n hn=>(abs_le.mp hn).2))

/-- The actual positive real nth-root normalization. -/
def normalizedRoot (n:ℕ):ℝ:=
  Real.log (n:ℝ)/(n:ℝ)*(A n:ℝ)^(1/(n:ℝ))

lemma normalizedRoot_eventual:
    ∀ᶠ n:ℕ in atTop,normalizedRoot n=Real.exp (Real.log 2-1+residual n):=by
  filter_upwards [eventually_log_data 0] with n hn
  have hnR:0<(n:ℝ):=by exact_mod_cast hn.1
  have hL:0<Real.log (n:ℝ):=by linarith [hn.2.1]
  have hA:0<(A n:ℝ):=by exact_mod_cast A_pos n
  unfold normalizedRoot
  rw [Real.rpow_def_of_pos hA]
  calc
    _=Real.exp (Real.log (Real.log (n:ℝ)/(n:ℝ)))*Real.exp (Real.log (A n:ℝ)*(1/(n:ℝ))):=by
      rw [Real.exp_log (div_pos hL hnR)]
    _=Real.exp (Real.log (Real.log (n:ℝ)/(n:ℝ))+Real.log (A n:ℝ)*(1/(n:ℝ))):=by rw [Real.exp_add]
    _=_:=by
      congr 1
      rw [Real.log_div hL.ne' hnR.ne']
      unfold residual baseTerm
      field_simp [hnR.ne']
      ring

/-- Complete original normalized root answer 2/e, not merely a
positive upper/lower constant or a factorial exponential rate. -/
theorem normalized_root_limit (W:WeakPrior)(P:PairPrior):
    Tendsto normalizedRoot atTop (𝓝 (2/Real.exp 1)):=by
  have h:Tendsto (fun n:ℕ=>Real.log 2-1+residual n) atTop (𝓝 (Real.log 2-1)):=by
    simpa using (tendsto_const_nhds (x:=Real.log 2-1)).add (residual_tendsto W P)
  have he:Tendsto (fun n:ℕ=>Real.exp (Real.log 2-1+residual n)) atTop (𝓝 (Real.exp (Real.log 2-1))):=
    (Real.continuous_exp.tendsto _).comp h
  rw [Real.exp_sub,Real.exp_log (by norm_num:0<(2:ℝ))] at he
  exact he.congr' (normalizedRoot_eventual.mono (fun _ h=>h.symm))

/-- Both exact main claims as posed by the pinned note. -/
theorem verified_elizalde (W:WeakPrior)(P:PairPrior):
    ((fun n:ℕ=>Real.log (A n:ℝ)-baseTerm n)=O[atTop]errTerm) ∧
    Tendsto (fun n:ℕ=>Real.log (n:ℝ)/(n:ℝ)*(A n:ℝ)^(1/(n:ℝ))) atTop (𝓝 (2/Real.exp 1)):=
  ⟨logarithmic_asymptotic W P, normalized_root_limit W P⟩

#print axioms logarithmic_error
#print axioms logarithmic_asymptotic
#print axioms normalized_root_limit
#print axioms verified_elizalde
end Elizalde

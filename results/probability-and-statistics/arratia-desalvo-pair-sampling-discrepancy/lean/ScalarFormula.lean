import Bases
import MomentIBP
import Curves

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace PairSampling

lemma moment_zero_deriv (B:Base) (r:ℝ) {t:ℝ} (ht:0≤t) :
    HasDerivAt (momentFn B 0 r) (-slopeMomentFn B 0 r t) t := by
  have H := (B.deriv t ht).mul (((hasDerivAt_id t).const_mul (-r)).exp)
  simp only [id_eq,mul_one] at H
  have he : -slopeMomentFn B 0 r t=(-B.g t*B.f t)*Real.exp (-r*t)+B.f t*(Real.exp (-r*t)*(-r)) := by unfold slopeMomentFn slopeFn momentFn; simp; ring
  rw [he,show momentFn B 0 r=(fun t=>B.f t*Real.exp (-r*t)) from funext (fun t=>by simp [momentFn])]; exact H
lemma finite_surv_total_deriv (n:ℕ) (hn:0<n) (r:ℝ) {t:ℝ} (ht:0≤t) :
    let B:=finiteBase n hn
    HasDerivAt (fun t=>momentFn B 0 r t+(r+1)*momentFn B 1 r t+r*momentFn B 2 r t)
      (-((r^2+n)*momentFn B 1 r t+(r^2+r*n)*momentFn B 2 r t)) t := by
  dsimp only
  let B:=finiteBase n hn
  have H0:=moment_zero_deriv B r ht
  have H1:HasDerivAt (momentFn B 1 r) (momentFn B 0 r t-slopeMomentFn B 1 r t) t := by simpa using momentFn_t_deriv B 0 r ht
  have H2:HasDerivAt (momentFn B 2 r) (2*momentFn B 1 r t-slopeMomentFn B 2 r t) t := by simpa [show (1:ℝ)+1=2 by norm_num] using momentFn_t_deriv B 1 r ht
  have H := (H0.add (H1.const_mul (r+1))).add (H2.const_mul r)
  have he : -((r^2+n)*momentFn B 1 r t+(r^2+r*n)*momentFn B 2 r t)=
      -slopeMomentFn B 0 r t+(r+1)*(momentFn B 0 r t-slopeMomentFn B 1 r t)+r*(2*momentFn B 1 r t-slopeMomentFn B 2 r t) := by
    unfold slopeMomentFn slopeFn momentFn B finiteBase
    simp only [pow_zero,pow_one,one_mul]
    have hp : (1+t)≠0:=by linarith
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    field_simp [hp] <;> ring
  change HasDerivAt _ _ t
  rw [he]; exact H
lemma finite_surv_total_int (n:ℕ) (hn:0<n) {r:ℝ} (hr:0<r) :
    (r^2+n)*moment (finiteBase n hn) 1 r+(r^2+r*n)*moment (finiteBase n hn) 2 r=1 := by
  let B:=finiteBase n hn
  have Hlim : Tendsto (fun t=>momentFn B 0 r t+(r+1)*momentFn B 1 r t+r*momentFn B 2 r t) atTop (𝓝 0) := by
    simpa using (((momentFn_limit B 0 hr).add ((momentFn_limit B 1 hr).const_mul (r+1))).add ((momentFn_limit B 2 hr).const_mul r))
  have Hd := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht=>finite_surv_total_deriv n hn r ht)
    ((((moment_int B 1 hr).const_mul (r^2+n)).add ((moment_int B 2 hr).const_mul (r^2+r*n))).neg) Hlim
  rw [integral_neg,integral_add ((moment_int B 1 hr).const_mul (r^2+n)) ((moment_int B 2 hr).const_mul (r^2+r*n)),integral_const_mul,integral_const_mul] at Hd
  have he : momentFn B 0 r 0+(r+1)*momentFn B 1 r 0+r*momentFn B 2 r 0=1 := by simp [B,finiteBase,momentFn]
  change -((r^2+n)*moment B 1 r+(r^2+r*n)*moment B 2 r)=0-(momentFn B 0 r 0+(r+1)*momentFn B 1 r 0+r*momentFn B 2 r 0) at Hd
  rw [he] at Hd; linarith
lemma dust_surv_total_deriv (r:ℝ) {t:ℝ} (ht:0≤t) :
    HasDerivAt (fun t=>momentFn dustBase 0 r t+r*momentFn dustBase 1 r t)
      (-((r^2+1)*momentFn dustBase 1 r t+r*momentFn dustBase 2 r t)) t := by
  have H0:=moment_zero_deriv dustBase r ht
  have H1:HasDerivAt (momentFn dustBase 1 r) (momentFn dustBase 0 r t-slopeMomentFn dustBase 1 r t) t:=by simpa using momentFn_t_deriv dustBase 0 r ht
  have H:=H0.add (H1.const_mul r)
  have he : -((r^2+1)*momentFn dustBase 1 r t+r*momentFn dustBase 2 r t)= -slopeMomentFn dustBase 0 r t+r*(momentFn dustBase 0 r t-slopeMomentFn dustBase 1 r t) := by
    unfold slopeMomentFn slopeFn momentFn dustBase; simp; ring
  rw [he]; exact H
lemma dust_surv_total_int {r:ℝ} (hr:0<r) : (r^2+1)*moment dustBase 1 r+r*moment dustBase 2 r=1 := by
  have Hlim : Tendsto (fun t=>momentFn dustBase 0 r t+r*momentFn dustBase 1 r t) atTop (𝓝 0) := by
    simpa using ((momentFn_limit dustBase 0 hr).add ((momentFn_limit dustBase 1 hr).const_mul r))
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht=>dust_surv_total_deriv r ht)
    ((((moment_int dustBase 1 hr).const_mul (r^2+1)).add ((moment_int dustBase 2 hr).const_mul r)).neg) Hlim
  rw [integral_neg,integral_add ((moment_int dustBase 1 hr).const_mul (r^2+1)) ((moment_int dustBase 2 hr).const_mul r),integral_const_mul,integral_const_mul] at H
  change -((r^2+1)*moment dustBase 1 r+r*moment dustBase 2 r)=0-(momentFn dustBase 0 r 0+r*momentFn dustBase 1 r 0) at H
  have he:momentFn dustBase 0 r 0+r*momentFn dustBase 1 r 0=1:=by simp [momentFn,dustBase]
  rw [he] at H; linarith

def finitePref (n:ℕ) (r:ℝ) : ℝ := (n:ℝ)*r^2*(r-1)/(r^2+n)
def dustPref (r:ℝ) : ℝ := r^3/(1+r^2)
lemma finiteWin_moment (n:ℕ) (hn:0<n) {r:ℝ} (hr:0<r) : finiteWin n r=r^2*(moment (finiteBase n hn) 1 r+moment (finiteBase n hn) 2 r) := by
  let B:=finiteBase n hn
  unfold finiteWin; change _=r^2*(moment B 1 r+moment B 2 r)
  unfold moment; rw [←integral_add (moment_int B 1 hr) (moment_int B 2 hr),←integral_const_mul]
  apply integral_congr_ae; exact Eventually.of_forall (fun t=>by
    change r^2*t*Real.exp (-(n+r:ℝ)*t)*(1+t)^n = r^2*(t^1*((1+t)^(n-1)*Real.exp (-(n:ℝ)*t))*Real.exp (-r*t)+t^2*((1+t)^(n-1)*Real.exp (-(n:ℝ)*t))*Real.exp (-r*t))
    rw [show -(n+r:ℝ)*t=-(n:ℝ)*t+(-r*t) by ring,Real.exp_add]
    have hp : (1+t)^n=(1+t)^(n-1)*(1+t):=by conv_lhs=>rw [show n=n-1+1 by omega,pow_succ]
    rw [hp]; ring)
lemma dustWin_moment {r:ℝ} (hr:0<r) : dustWin r=r^2*moment dustBase 1 r := by
  unfold dustWin moment; rw [←integral_const_mul]
  apply integral_congr_ae; exact Eventually.of_forall (fun t=>by unfold momentFn dustBase; simp only [pow_one,sub_eq_add_neg,Real.exp_add]; ring_nf)
lemma finite_raw_formula (n:ℕ) (hn:0<n) {r:ℝ} (hr:0<r) :
    finiteRaw n r=finitePref n r*moment (finiteBase n hn) 2 r := by
  unfold finiteRaw finitePref; rw [finiteWin_moment n hn hr]
  have H := finite_surv_total_int n hn hr
  have hp:0<r^2+(n:ℝ):=by positivity
  field_simp [hp.ne']
  nlinarith [congrArg (fun x:ℝ=>r^2*x) H]
lemma dust_raw_formula {r:ℝ} (hr:0<r) : dustRaw r=dustPref r*moment dustBase 2 r := by
  unfold dustRaw dustPref; rw [dustWin_moment hr]
  have H:=dust_surv_total_int hr
  have hp:0<1+r^2:=by positivity
  field_simp [hp.ne']; nlinarith [congrArg (fun x:ℝ=>r^2*x) H]
end PairSampling

import Signs
import BoolLaw
import Six
import Taylor
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open Finset
noncomputable section
namespace RS

def p2 (_ : Bool) : ℝ := 1/2
def w2 (q : ℝ) (b : Bool) := p2 b/wt q b
def prob2 (q : ℝ) {n : ℕ} (x : Fin n→Bool) := ∏ i,wt q (x i)
def delta2 (q : ℝ) {n : ℕ} (x : Fin n→Bool) := (∑ i,inc q (x i))/n
def est2 (q : ℝ) {n : ℕ} (x : Fin n→Bool) :=
  (∑ i,w2 q (x i)*sgn (x i))/(∑ i,w2 q (x i))
def mse2 (q : ℝ) (n : ℕ) := ∑ x : Fin n→Bool,prob2 q x*(est2 q x)^2
def var2 (q : ℝ) := ∑ b : Bool,wt q b*(w2 q b*sgn b)^2
def exp2 (q : ℝ) (n : ℕ) (f : ℝ→ℝ) := ∑ x : Fin n→Bool,prob2 q x*f (delta2 q x)
def mom2 (q : ℝ) (n k : ℕ) := exp2 q n (fun x=>x^k)

theorem p2_sum : ∑ b : Bool,p2 b=1 := by rw [Fintype.sum_bool]; norm_num [p2]
theorem wt_sum (q : ℝ) : ∑ b : Bool,wt q b=1 := by simp [Fintype.sum_bool,wt]
theorem wt_pos {q : ℝ} (hq : 0<q) (hq1 : q<1) (b : Bool) : 0<wt q b := by
  cases b <;> simp [wt] <;> linarith
theorem p2_pos (b : Bool) : 0<p2 b := by norm_num [p2]
theorem p2_mean : ∑ b : Bool,p2 b*sgn b=0 := by rw [Fintype.sum_bool]; norm_num [p2,sgn]
theorem prob2_sum (q : ℝ) (n : ℕ) : ∑ x : Fin n→Bool,prob2 q x=1 := by
  unfold prob2
  simpa only [Fintype.piFinset_univ,wt_sum,prod_const_one] using
    (Finset.prod_univ_sum (κ:=fun _ : Fin n=>Bool) (fun _=>univ) (fun _=>wt q)).symm
theorem prob2_pos {q : ℝ} (hq : 0<q) (hq1 : q<1) {n : ℕ} (x : Fin n→Bool) : 0<prob2 q x :=
  prod_pos fun i _=>wt_pos hq hq1 _
theorem w2_pos {q : ℝ} (hq : 0<q) (hq1 : q<1) (b : Bool) : 0<w2 q b :=
  div_pos (p2_pos b) (wt_pos hq hq1 b)

theorem w2_g {q : ℝ} (hq : 0<q) (hq1 : q<1) (b : Bool) :
    w2 q b*sgn b=inc q b/(2*(q*(1-q))) := by
  cases b <;> simp [w2,wt,p2,sgn,inc] <;>
    field_simp [hq.ne',show 1-q≠0 by linarith] <;> ring
theorem w2_inc {q : ℝ} (hq : 0<q) (hq1 : q<1) (b : Bool) :
    w2 q b=1+((1-2*q)/(2*(q*(1-q))))*inc q b := by
  cases b <;> simp [w2,wt,p2,inc] <;>
    field_simp [hq.ne',show 1-q≠0 by linarith] <;> ring

theorem delta2_bound (q : ℝ) {n : ℕ} (hn : 0<n) (x : Fin n→Bool) :
    -q≤delta2 q x ∧ delta2 q x≤1-q := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have H (b : Bool) : -q ≤ inc q b ∧ inc q b ≤ 1-q := by cases b <;> simp [inc] <;> linarith
  constructor
  · apply (le_div_iff₀ hn').2
    simpa [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using
      sum_le_sum (s:=univ) (fun i (_ : i∈univ)=>(H (x i)).1)
  · apply (div_le_iff₀ hn').2
    have H' := sum_le_sum (s:=univ) (fun i (_ : i∈univ)=>(H (x i)).2)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H'
    exact H'.trans_eq (by ring)

theorem est2_eq {q : ℝ} (hq : 0<q) (hq1 : q<1) {n : ℕ} (hn : 0<n) (x : Fin n→Bool) :
    est2 q x=delta2 q x/(2*(q*(1-q))+(1-2*q)*delta2 q x) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  let v := q*(1-q)
  let s := 1-2*q
  let S := ∑ i,inc q (x i)
  have hv : 0<v := by positivity
  have hb := delta2_bound q hn x
  have hd : 0<2*v+s*delta2 q x := (lt_min hq (by linarith : 0<1-q)).trans_le (denom_lower q _ hb.1 hb.2)
  have hnum : ∑ i,w2 q (x i)*sgn (x i)=S/(2*v) := by
    simp_rw [w2_g hq hq1]
    simp only [div_eq_mul_inv,←sum_mul]
    rfl
  have hden : ∑ i,w2 q (x i)=n+(s/(2*v))*S := by
    simp_rw [w2_inc hq hq1,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hdenp : 0<(n:ℝ)+(s/(2*v))*S := by
    rw [←hden]
    exact sum_pos (fun i _=>w2_pos hq hq1 (x i)) (Finset.univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩)
  rw [est2,hnum,hden]
  change S/(2*v)/((n:ℝ)+(s/(2*v))*S)=(S/n)/(2*v+s*(S/n))
  have hd' : 0<2*v+s*(S/n) := hd
  field_simp [hv.ne',hn'.ne',hdenp.ne',hd'.ne'] <;> ring

theorem var2_eq {q : ℝ} (hq : 0<q) (hq1 : q<1) : var2 q=1/(4*(q*(1-q))) := by
  unfold var2
  rw [Fintype.sum_bool]
  simp [w2,wt,p2,sgn]
  field_simp [hq.ne',show 1-q≠0 by linarith] <;> ring

theorem exp2_mono {q : ℝ} (hq : 0<q) (hq1 : q<1) {n : ℕ} {f h : ℝ→ℝ}
    (H : ∀ t, -q≤t → t≤1-q → f t≤h t) (hn : 0<n) :
    exp2 q n f≤exp2 q n h := by
  unfold exp2
  exact sum_le_sum fun x _=>mul_le_mul_of_nonneg_left
    (H _ (delta2_bound q hn x).1 (delta2_bound q hn x).2) (prob2_pos hq hq1 x).le
theorem exp2_add (q : ℝ) (n : ℕ) (f h : ℝ→ℝ) :
    exp2 q n (fun x=>f x+h x)=exp2 q n f+exp2 q n h := by simp [exp2,mul_add,sum_add_distrib]
theorem exp2_sub (q : ℝ) (n : ℕ) (f h : ℝ→ℝ) :
    exp2 q n (fun x=>f x-h x)=exp2 q n f-exp2 q n h := by simp [exp2,mul_sub,sum_sub_distrib]
theorem exp2_scale (q : ℝ) (n : ℕ) (c : ℝ) (f : ℝ→ℝ) :
    exp2 q n (fun x=>c*f x)=c*exp2 q n f := by
  unfold exp2
  rw [mul_sum]
  exact sum_congr rfl fun x _=>by ring
theorem exp2_abs {q : ℝ} (hq : 0<q) (hq1 : q<1) (n : ℕ) (f : ℝ→ℝ) :
    |exp2 q n f|≤exp2 q n (fun x=>|f x|) := by
  unfold exp2
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  exact sum_le_sum fun x _=>by rw [abs_mul,abs_of_pos (prob2_pos hq hq1 x)]

theorem mom2_run (q : ℝ) (n k : ℕ) :
    mom2 q n k=run q (fun t=>t^k) n 0/(n:ℝ)^k := by
  rw [run_law]
  unfold mom2 exp2 delta2 prob2
  simp only [zero_add,div_eq_mul_inv,mul_pow,inv_pow,←mul_assoc,←sum_mul]
theorem moment2 (q : ℝ) {n : ℕ} (hn : 0<n) :
    mom2 q n 2=q*(1-q)/(n:ℝ) := by
  have h : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [mom2_run,run_two]
  norm_num
  field_simp [h] <;> ring
theorem moment3 (q : ℝ) {n : ℕ} (hn : 0<n) :
    mom2 q n 3=q*(1-q)*(1-2*q)/(n:ℝ)^2 := by
  have h : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [mom2_run,run_three]
  norm_num
  field_simp [h] <;> ring
theorem moment4 (q : ℝ) {n : ℕ} (hn : 0<n) :
    mom2 q n 4=3*(q*(1-q))^2/(n:ℝ)^2+q*(1-q)*(1-6*q*(1-q))/(n:ℝ)^3 := by
  have h : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [mom2_run,run_four]
  norm_num
  field_simp [h] <;> ring
theorem moment6 (q : ℝ) {n : ℕ} (hn : 0<n) :
    mom2 q n 6=(let v:=q*(1-q); v*(1-30*v+120*v^2)/(n:ℝ)^5+v^2*(25-130*v)/(n:ℝ)^4+15*v^3/(n:ℝ)^3) := by
  have h : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [mom2_run,run_six]
  norm_num
  field_simp [h] <;> ring

theorem moment4_bound {q : ℝ} (hq : 0<q) (hq1 : q<1) {n : ℕ} (hn : 0<n) :
    mom2 q n 4≤4/(n:ℝ)^2 := by
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hp : 0<(n:ℝ) := by linarith
  let v := q*(1-q)
  have hv : 0≤v := by positivity
  have hv1 : v≤1 := by unfold v; nlinarith
  have hv2 : v^2≤1 := by nlinarith
  have H : v*(1-6*v)≤1 := by nlinarith
  have hd23 : (n:ℝ)^2≤(n:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_left hn' (show 0≤(n:ℝ)^2 by positivity)]
  rw [moment4 q hn,show 1-6*q*(1-q)=1-6*(q*(1-q)) by ring]
  change 3*v^2/(n:ℝ)^2+v*(1-6*v)/(n:ℝ)^3≤4/(n:ℝ)^2
  calc
    _ ≤ 3/(n:ℝ)^2+1/(n:ℝ)^3 := add_le_add (div_le_div_of_nonneg_right (by linarith) (by positivity)) (div_le_div_of_nonneg_right H (by positivity))
    _ ≤ 3/(n:ℝ)^2+1/(n:ℝ)^2 := add_le_add le_rfl (one_div_le_one_div_of_le (by positivity : 0<(n:ℝ)^2) hd23)
    _ = _ := by ring

theorem moment6_bound {q : ℝ} (hq : 0<q) (hq1 : q<1) {n : ℕ} (hn : 0<n) :
    mom2 q n 6≤321/(n:ℝ)^3 := by
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hp : 0<(n:ℝ) := by linarith
  let v := q*(1-q)
  have hv : 0≤v := by positivity
  have hv1 : v≤1 := by unfold v; nlinarith
  have hv2 : v^2≤1 := by nlinarith
  have hv3 : v^3≤1 := pow_le_one₀ (n:=3) hv hv1
  have H1 : v*(1-30*v+120*v^2)≤151 := by
    nlinarith [show 0≤v^2 by positivity]
  have H2 : v^2*(25-130*v)≤155 := by
    nlinarith [show 0≤v^3 by positivity]
  rw [moment6 q hn]
  change v*(1-30*v+120*v^2)/(n:ℝ)^5+v^2*(25-130*v)/(n:ℝ)^4+15*v^3/(n:ℝ)^3≤321/(n:ℝ)^3
  have h53 : (n:ℝ)^3≤(n:ℝ)^5 := by nlinarith [mul_le_mul_of_nonneg_left (show 1≤(n:ℝ)^2 by nlinarith) (show 0≤(n:ℝ)^3 by positivity)]
  have h43 : (n:ℝ)^3≤(n:ℝ)^4 := by nlinarith [mul_le_mul_of_nonneg_left hn' (show 0≤(n:ℝ)^3 by positivity)]
  calc
    _ ≤ 151/(n:ℝ)^5+155/(n:ℝ)^4+15/(n:ℝ)^3 :=
      add_le_add (add_le_add (div_le_div_of_nonneg_right H1 (by positivity))
      (div_le_div_of_nonneg_right H2 (by positivity))) (div_le_div_of_nonneg_right (by linarith) (by positivity))
    _ ≤ 151/(n:ℝ)^3+155/(n:ℝ)^3+15/(n:ℝ)^3 :=
      add_le_add (add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity) h53)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) h43)) le_rfl
    _ = _ := by ring

theorem abs_five_scalar {N : ℝ} (hN : 0<N) (x : ℝ) :
    |x|^5≤(x^4+N*x^6)/(2*Real.sqrt N) := by
  have hs : 0<Real.sqrt N := Real.sqrt_pos.2 hN
  have hs2 := Real.sq_sqrt hN.le
  apply (le_div_iff₀ (by positivity : 0<2*Real.sqrt N)).2
  rw [←show |x|^4=x^4 by rw [←abs_pow,abs_of_nonneg (by positivity : 0≤x^4)],←show |x|^6=x^6 by rw [←abs_pow,abs_of_nonneg (by positivity : 0≤x^6)]]
  nlinarith [sq_nonneg (|x|^2-Real.sqrt N*|x|^3),
    congrArg (fun z:ℝ=>z*|x|^6) hs2]
theorem abs_five_bound {q : ℝ} (hq : 0<q) (hq1 : q<1) {n : ℕ} (hn : 0<n) :
    exp2 q n (fun x=>|x|^5)≤(163:ℝ)/((n:ℝ)^2*Real.sqrt n) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn'
  have H := exp2_mono hq hq1 (fun t _ _=>abs_five_scalar hn' t) hn
  have E : exp2 q n (fun x=>(x^4+n*x^6)/(2*Real.sqrt n))=
    (mom2 q n 4+n*mom2 q n 6)/(2*Real.sqrt n) := by
    simp only [div_eq_inv_mul,exp2_scale,exp2_add,mom2]
  rw [E] at H
  refine H.trans ?_
  have HH := add_le_add (moment4_bound hq hq1 hn)
    (mul_le_mul_of_nonneg_left (moment6_bound hq hq1 hn) hn'.le)
  refine (div_le_div_of_nonneg_right HH (by positivity)).trans ?_
  apply (le_div_iff₀ (by positivity : 0<(n:ℝ)^2*Real.sqrt n)).2
  field_simp [hs.ne',hn'.ne'] <;> nlinarith

theorem mse2_exp {q : ℝ} (hq : 0<q) (hq1 : q<1) {n : ℕ} (hn : 0<n) :
    mse2 q n=exp2 q n (fun δ=>δ^2/(2*(q*(1-q))+(1-2*q)*δ)^2) := by
  unfold mse2 exp2
  apply sum_congr rfl
  intro x _
  rw [est2_eq hq hq1 hn,div_pow]

end RS

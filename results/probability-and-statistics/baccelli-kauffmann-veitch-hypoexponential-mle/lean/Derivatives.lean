import Series
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Set Filter Topology
namespace BKV
noncomputable section
def LR (i : ℕ) (z : ℝ) : ℝ := A i z/A 0 z
def L1 (z : ℝ) : ℝ := LR 1 z
def L2 (z : ℝ) : ℝ := LR 2 z-LR 1 z^2
def L3 (z : ℝ) : ℝ := LR 3 z-3*LR 1 z*LR 2 z+2*LR 1 z^3
lemma LR_bounds (i : ℕ) {z : ℝ} (hz : 0≤z) : LR i z∈Icc (0:ℝ) 1 :=
  ⟨div_nonneg (A_pos i hz).le (A_pos 0 hz).le, (div_le_one (A_pos 0 hz)).2 (A_le i hz)⟩
lemma L_bounds {z : ℝ} (hz : 0≤z) : |L1 z|≤1 ∧ |L2 z|≤2 ∧ |L3 z|≤6 := by
  have h1 := LR_bounds 1 hz
  have h2 := LR_bounds 2 hz
  have h3 := LR_bounds 3 hz
  have hsq : LR 1 z^2≤1 := by simpa using pow_le_pow_left₀ h1.1 h1.2 2
  have hc : LR 1 z^3≤1 := by simpa using pow_le_pow_left₀ h1.1 h1.2 3
  have h12 := mul_le_mul h1.2 h2.2 h2.1 zero_le_one
  have h12n := mul_nonneg h1.1 h2.1
  unfold L1 L2 L3
  rw [abs_of_nonneg h1.1,abs_le,abs_le]
  exact ⟨h1.2,⟨by linarith [hsq,h2.1],by nlinarith [sq_nonneg (LR 1 z),h2.2]⟩,
    ⟨by nlinarith [h3.1,h12, pow_nonneg h1.1 3],by nlinarith [h3.2,h12n,hc]⟩⟩
private lemma resetD {f : ℝ → ℝ} {a b t : ℝ} (h : HasDerivAt f a t)
    (e : b = a) : HasDerivAt f b t := by rw [e]; exact h
lemma logA_deriv {z : ℝ} (hz : 0≤z) : HasDerivAt (fun y => Real.log (A 0 y)) (L1 z) z := by
  refine resetD ((Real.hasDerivAt_log (A_pos 0 hz).ne').comp z (A_deriv 0 z)) ?_
  unfold L1 LR
  ring
lemma LR_deriv (i : ℕ) {z : ℝ} (hz : 0≤z) :
    HasDerivAt (LR i) (LR (i+1) z-LR i z*LR 1 z) z := by
  refine resetD ((A_deriv i z).div (A_deriv 0 z) (A_pos 0 hz).ne') ?_
  unfold LR
  field_simp [(A_pos 0 hz).ne'] <;> ring
lemma L1_deriv {z : ℝ} (hz : 0≤z) : HasDerivAt L1 (L2 z) z := by
  refine resetD (LR_deriv 1 hz) ?_
  simp [L2,pow_two]
lemma L2_deriv {z : ℝ} (hz : 0≤z) : HasDerivAt L2 (L3 z) z := by
  refine resetD ((LR_deriv 2 hz).sub ((LR_deriv 1 hz).pow 2)) ?_
  unfold L3; norm_num <;> ring
lemma L_initial : L1 0=1/6 ∧ L2 0= -(1/90) := by
  obtain ⟨h0,h1,h2⟩ := A_initial
  norm_num [L1,L2,LR,h0,h1,h2]

def Q (r h : ℝ) : ℝ := r^2-h
def qprime (r v w : ℝ) : ℝ := 2*r*v-w
def localLog (r h x : ℝ) : ℝ :=
  Real.log (Q r h)+Real.log x-r*x+Real.log (A 0 (h*x^2))
def D1 (r h x v w : ℝ) : ℝ :=
  qprime r v w/Q r h-v*x+L1 (h*x^2)*(w*x^2)
def D2 (r h x v w : ℝ) : ℝ :=
  2*v^2/Q r h-(qprime r v w/Q r h)^2+L2 (h*x^2)*(w*x^2)^2
def D3 (r h x v w : ℝ) : ℝ :=
  -6*v^2*qprime r v w/(Q r h)^2+2*(qprime r v w)^3/(Q r h)^3+L3 (h*x^2)*(w*x^2)^3
lemma line_r_deriv (r v t : ℝ) : HasDerivAt (fun s => r+s*v) v t := by
  simpa [add_comm,mul_comm,Pi.add_def] using ((hasDerivAt_id' t).mul_const v).const_add r
lemma line_Q_deriv (r h v w t : ℝ) :
    HasDerivAt (fun s => Q (r+s*v) (h+s*w)) (qprime (r+t*v) v w) t := by
  refine resetD (((line_r_deriv r v t).pow 2).sub (line_r_deriv h w t)) ?_
  unfold qprime; norm_num <;> ring
lemma line_prime_deriv (r v w t : ℝ) :
    HasDerivAt (fun s => qprime (r+s*v) v w) (2*v^2) t := by
  refine resetD ((((line_r_deriv r v t).const_mul 2).mul_const v).sub_const w) ?_
  ring
lemma line_z_deriv (h x w t : ℝ) :
    HasDerivAt (fun s => (h+s*w)*x^2) (w*x^2) t :=
  (line_r_deriv h w t).mul_const _
lemma local_D1 (r h x v w t : ℝ) (hq : 0<Q (r+t*v) (h+t*w)) (hh : 0≤h+t*w) :
    HasDerivAt (fun s => localLog (r+s*v) (h+s*w) x) (D1 (r+t*v) (h+t*w) x v w) t := by
  have Hq := (Real.hasDerivAt_log hq.ne').comp t (line_Q_deriv r h v w t)
  have Hz := (logA_deriv (z:=(h+t*w)*x^2) (mul_nonneg hh (sq_nonneg _))).comp t (line_z_deriv h x w t)
  refine resetD (((Hq.add_const (Real.log x)).sub ((line_r_deriv r v t).mul_const x)).add Hz) ?_
  unfold D1; ring
lemma local_D2 (r h x v w t : ℝ) (hq : 0<Q (r+t*v) (h+t*w)) (hh : 0≤h+t*w) :
    HasDerivAt (fun s => D1 (r+s*v) (h+s*w) x v w) (D2 (r+t*v) (h+t*w) x v w) t := by
  have Hq := (line_prime_deriv r v w t).div (line_Q_deriv r h v w t) hq.ne'
  have Hz := ((L1_deriv (z:=(h+t*w)*x^2) (mul_nonneg hh (sq_nonneg _))).comp t (line_z_deriv h x w t)).mul_const (w*x^2)
  refine resetD ((Hq.sub_const (v*x)).add Hz) ?_
  unfold D2; field_simp [hq.ne'] <;> ring
lemma local_D3 (r h x v w t : ℝ) (hq : 0<Q (r+t*v) (h+t*w)) (hh : 0≤h+t*w) :
    HasDerivAt (fun s => D2 (r+s*v) (h+s*w) x v w) (D3 (r+t*v) (h+t*w) x v w) t := by
  have Hq := (hasDerivAt_const t (2*v^2)).div (line_Q_deriv r h v w t) hq.ne'
  have Hp := ((line_prime_deriv r v w t).div (line_Q_deriv r h v w t) hq.ne').pow 2
  have Hz := ((L2_deriv (z:=(h+t*w)*x^2) (mul_nonneg hh (sq_nonneg _))).comp t (line_z_deriv h x w t)).mul_const ((w*x^2)^2)
  refine resetD ((Hq.sub Hp).add Hz) ?_
  unfold D3; simp only [Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hq.ne'] <;> ring
def scoreR (g x : ℝ) : ℝ := 2/g-x
def scoreH (g x : ℝ) : ℝ := -1/g^2+x^2/6
lemma score_at_truth {g : ℝ} (hg : 0<g) (x v w : ℝ) :
    D1 g 0 x v w=v*scoreR g x+w*scoreH g x := by
  unfold D1 scoreR scoreH Q qprime
  rw [sub_zero,zero_mul,L_initial.1]
  field_simp [hg.ne'] <;> ring
lemma hessian_at_truth {g : ℝ} (hg : 0<g) (x v w : ℝ) :
    D2 g 0 x v w=-(2/g^2)*v^2+2*(2/g^3)*v*w+(-1/g^4-x^4/90)*w^2 := by
  unfold D2 Q qprime
  rw [sub_zero,zero_mul,L_initial.2]
  field_simp [hg.ne'] <;> ring
end
end BKV

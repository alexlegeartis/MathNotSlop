import Coeff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
open scoped BigOperators
open MvPolynomial
namespace MM
noncomputable section
lemma smooth_ev {d} (p : Poly d) : ContDiff ℝ ⊤ (ev p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have h : ev (C a : Poly d) = fun _ => a := by ext z; simp [ev]
      rw [h]; fun_prop
  | add p q hp hq =>
      have h : ev (p+q) = fun z => ev p z + ev q z := by ext z; simp [ev]
      rw [h]
      exact hp.add hq
  | mul_X p i hp =>
      have h : ev (p * X i) = fun z => ev p z * z i := by ext z; simp [ev]
      rw [h]
      exact hp.mul (contDiff_apply ℝ ℝ i)
lemma smooth_gr {d} (p : Poly d) : ContDiff ℝ ⊤ (gr p) := by
  apply contDiff_pi.mpr
  intro i
  exact smooth_ev (pderiv i p)
lemma smooth_symval {d} (p : Poly d) : ContDiff ℝ ⊤ (symval p) :=
  (smooth_ev p).add ((smooth_ev p).comp contDiff_id.neg)
lemma smooth_symgrad {d} (p : Poly d) : ContDiff ℝ ⊤ (symgrad p) :=
  (smooth_gr p).sub ((smooth_gr p).comp contDiff_id.neg)
lemma smooth_dot {d} : ContDiff ℝ ⊤ (fun p : V d × V d => dot p.1 p.2) := by
  unfold dot
  fun_prop
lemma smooth_disp {d} (p : Poly d) : ContDiff ℝ ⊤ (displacement p) := by
  unfold displacement
  have h := smooth_symval p
  have g := smooth_symgrad p
  have a : ContDiff ℝ ⊤ (fun u => dot u (symgrad p u)) :=
    smooth_dot.comp (contDiff_id.prodMk g)
  fun_prop
lemma gr_add {d} (p q : Poly d) (z : V d) : gr (p+q) z = gr p z + gr q z := by
  ext i; simp [gr,ev]
lemma gr_const {d} (a : ℝ) (z : V d) : gr (C a) z = 0 := by
  ext i; simp [gr,ev]
lemma dot_gr_var {d} (i : Fin d) (z w : V d) : dot (gr (X i) z) w = w i := by
  classical
  simp [dot,gr,ev,Pi.single_apply]
lemma deriv_ev {d} (p : Poly d) (z w : V d) :
    HasDerivAt (fun t : ℝ => ev p (z+t • w)) (dot (gr p z) w) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa [ev,gr_const,dot] using (hasDerivAt_const (0:ℝ) a)
  | add p q hp hq =>
    rw [gr_add,dot_add_left]
    have he : (fun t : ℝ => ev (p+q) (z+t • w)) =
        (fun t : ℝ => ev p (z+t • w)) + (fun t : ℝ => ev q (z+t • w)) := by ext t; simp [ev]
    rw [he]
    exact HasDerivAt.add hp hq
  | mul_X p i hp =>
    have hv : HasDerivAt (fun t : ℝ => (z+t • w) i) (w i) 0 := by
      simpa using (HasDerivAt.const_add (z i) ((hasDerivAt_id (0:ℝ)).mul_const (w i)))
    have he : (fun t : ℝ => ev (p*X i) (z+t • w)) =
        (fun t : ℝ => ev p (z+t • w)) * (fun t : ℝ => (z+t • w) i) := by ext t; simp [ev]
    rw [he,gr_mul,dot_add_left,dot_smul_left,dot_smul_left,dot_gr_var]
    simpa [ev,mul_comm,add_comm] using hp.mul hv
lemma grad_symval {d} (p : Poly d) (z w : V d) :
    HasDerivAt (fun t : ℝ => symval p (z+t • w)) (dot (symgrad p z) w) 0 := by
  have h₁ := deriv_ev p z w
  have h₂ := deriv_ev p (-z) (-w)
  have he : (fun t : ℝ => symval p (z+t • w)) =
      (fun t : ℝ => ev p (z+t • w)) + (fun t : ℝ => ev p (-z+t • (-w))) := by
    ext t
    change ev p (z+t • w) + ev p (-(z+t • w)) =
      ev p (z+t • w) + ev p (-z+t • (-w))
    rw [neg_add,smul_neg]
  rw [he,symgrad,dot_sub_left]
  have hd : dot (gr p (-z)) (-w) = - dot (gr p (-z)) w := by
    rw [dot_comm (gr p (-z)) (-w),dot_neg_left,dot_comm w (gr p (-z))]
  simpa only [hd,sub_eq_add_neg] using HasDerivAt.add h₁ h₂
end
end MM

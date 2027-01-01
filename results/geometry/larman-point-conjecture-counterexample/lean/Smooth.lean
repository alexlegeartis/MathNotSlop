import Base
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
namespace Larman
noncomputable section

def adot (x v : V) : ℝ := x.1*v.1+x.2.1*v.2.1
def bdot (x v : V) : ℝ := x.2.2.1*v.2.2.1+x.2.2.2*v.2.2.2
def grad (x : V) : V := ((2+4*a x)*x.1,(2+4*a x)*x.2.1,2*x.2.2.1,2*x.2.2.2)
def Hess (x v : V) : ℝ := 2*dot v v+4*a x*a v+8*(adot x v)^2
lemma smooth_F : ContDiff ℝ ⊤ F := by
  unfold F a b
  fun_prop
lemma dot_grad (x v : V) : dot (grad x) v = 2*dot x v+4*a x*adot x v := by
  unfold dot grad adot
  ring
lemma adot_line (x v : V) (t : ℝ) :
    adot (x+t • v) v = adot x v+t*a v := by
  simp [adot,a,smul_eq_mul]; ring
lemma bdot_line (x v : V) (t : ℝ) :
    bdot (x+t • v) v = bdot x v+t*b v := by
  simp [bdot,b,smul_eq_mul]; ring
lemma a_line (x v : V) (t : ℝ) :
    a (x+t • v) = a x+2*t*adot x v+t^2*a v := by
  simp [a,adot,smul_eq_mul]; ring
lemma b_line (x v : V) (t : ℝ) :
    b (x+t • v) = b x+2*t*bdot x v+t^2*b v := by
  simp [b,bdot,smul_eq_mul]; ring
lemma resetD {f g : ℝ → ℝ} {a b t : ℝ} (h : HasDerivAt f a t)
    (hf : ∀ s, f s = g s) (hab : a=b) : HasDerivAt g b t := by
  rw [← funext hf,← hab]
  exact h
lemma affineD (A B t : ℝ) : HasDerivAt (fun s => A+B*s) B t := by
  apply resetD ((hasDerivAt_const t A).add ((hasDerivAt_id t).const_mul B))
  · intro s; rfl
  · ring
lemma quadD (A B C t : ℝ) : HasDerivAt (fun s => A+B*s+C*s^2) (B+2*C*t) t := by
  apply resetD ((affineD A B t).add (((hasDerivAt_id t).pow 2).const_mul C))
  · intro s; rfl
  · norm_num [id]; ring
lemma a_line_deriv (x v : V) (t : ℝ) :
    HasDerivAt (fun t => a (x+t • v)) (2*adot (x+t • v) v) t := by
  apply resetD (quadD (a x) (2*adot x v) (a v) t)
  · intro s; rw [a_line]; ring
  · rw [adot_line]; ring
lemma b_line_deriv (x v : V) (t : ℝ) :
    HasDerivAt (fun t => b (x+t • v)) (2*bdot (x+t • v) v) t := by
  apply resetD (quadD (b x) (2*bdot x v) (b v) t)
  · intro s; rw [b_line]; ring
  · rw [bdot_line]; ring
lemma F_line_deriv (x v : V) (t : ℝ) :
    HasDerivAt (fun t => F (x+t • v)) (dot (grad (x+t • v)) v) t := by
  apply resetD (((a_line_deriv x v t).add (b_line_deriv x v t)).add ((a_line_deriv x v t).pow 2))
  · intro s; rfl
  · rw [dot_grad]
    unfold adot bdot dot
    norm_num
    ring
lemma adot_line_deriv (x v : V) (t : ℝ) :
    HasDerivAt (fun t => adot (x+t • v) v) (a v) t := by
  apply resetD (affineD (adot x v) (a v) t)
  · intro s; rw [adot_line]; ring
  · rfl
lemma dot_line_deriv (x v : V) (t : ℝ) :
    HasDerivAt (fun t => dot (x+t • v) v) (dot v v) t := by
  apply resetD (affineD (dot x v) (dot v v) t)
  · intro s; simp; ring
  · rfl
lemma grad_line_deriv (x v : V) (t : ℝ) :
    HasDerivAt (fun t => dot (grad (x+t • v)) v) (Hess (x+t • v) v) t := by
  apply resetD (((dot_line_deriv x v t).const_mul 2).add
    (((a_line_deriv x v t).const_mul 4).mul (adot_line_deriv x v t)))
  · intro s; exact (dot_grad (x+s • v) v).symm
  · unfold Hess; ring
lemma line_second (x v : V) (t : ℝ) :
    deriv (deriv (fun s : ℝ => F (x+s • v))) t = Hess (x+t • v) v := by
  have he : deriv (fun s : ℝ => F (x+s • v)) = fun s => dot (grad (x+s • v)) v := by
    funext s
    exact (F_line_deriv x v s).deriv
  rw [he]
  exact (grad_line_deriv x v t).deriv
lemma Hess_lower (x v : V) : 2*dot v v ≤ Hess x v := by
  unfold Hess
  linarith [mul_nonneg (a_nonneg x) (a_nonneg v),sq_nonneg (adot x v)]
lemma Hess_pos (x : V) {v : V} (hv : v ≠ 0) : 0 < Hess x v := by
  have hh := Hess_lower x v
  linarith [dot_pos hv]
lemma grad_radial (x : V) : dot (grad x) x = 2*(a x+b x)+4*(a x)^2 := by
  rw [dot_grad,dot_self]
  unfold a adot
  ring
lemma grad_nonzero {x : V} (hx : F x=1) : grad x ≠ 0 := by
  intro hg
  have H := grad_radial x
  rw [hg,dot_zero_left] at H
  unfold F at hx
  nlinarith [sq_nonneg (a x),a_nonneg x,b_nonneg x]
lemma fderiv_gradient (x v : V) : fderiv ℝ F x v = dot (grad x) v := by
  have hline : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    have H := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const v)
    change HasDerivAt (fun t : ℝ => x+t • v) (0+(1:ℝ) • v) 0 at H
    simpa only [one_smul,zero_add] using H
  have hF := (smooth_F.differentiable (by simp) x).hasFDerivAt
  have hcomp := hF.comp_hasDerivAt_of_eq (0:ℝ) hline (by simp)
  have h1 := (F_line_deriv x v 0).deriv
  have h2 := hcomp.deriv
  simpa [Function.comp_def] using h2.symm.trans h1
lemma fderiv_nonzero {x : V} (hx : F x=1) : fderiv ℝ F x ≠ 0 := by
  intro h
  have hh := fderiv_gradient x (grad x)
  rw [h,ContinuousLinearMap.zero_apply] at hh
  exact grad_nonzero hx (eq_zero_of_dot_zero hh.symm)
def secondForm (x v : V) : ℝ := Hess x v / Real.sqrt (dot (grad x) (grad x))
lemma secondForm_pos {x v : V} (hx : F x=1) (hv : v ≠ 0) :
    0 < secondForm x v := by
  exact div_pos (Hess_pos x hv) (Real.sqrt_pos.2 (dot_pos (grad_nonzero hx)))
end
end Larman

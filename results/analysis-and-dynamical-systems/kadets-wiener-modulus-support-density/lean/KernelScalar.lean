import Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
open scoped ENNReal
open Set Complex
namespace KMW
noncomputable section

def a : ℝ := 3/4
def α : ℝ := 1/16
def β : ℝ := 5/8
def νexp : ℝ := 11/16
def κ : ℝ := Real.cos (3*Real.pi/8)
lemma κpos : 0<κ := by unfold κ; apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [Real.pi_pos]
lemma κle : κ≤1 := Real.cos_le_one _
def powker (w : ℂ) : ℂ := w^(-(a:ℂ))

lemma norm_cpow_real (w : ℂ) (hw : w≠0) (t : ℝ) : ‖w^(t:ℂ)‖=‖w‖^t := by
  rw [Complex.cpow_def_of_ne_zero hw,Complex.norm_exp,Complex.mul_re,Complex.log_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hw),mul_comm]
lemma powker_norm (w : ℂ) (hw : w≠0) : ‖powker w‖=‖w‖^(-a) := by
  unfold powker
  rw [←Complex.ofReal_neg,norm_cpow_real w hw]
lemma powker_sector (w : ℂ) (hw : 0<w.re) : κ*‖powker w‖≤(powker w).re := by
  have hn : w≠0 := by intro h; rw [h,Complex.zero_re] at hw; linarith
  have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have he : (powker w).re=‖powker w‖*Real.cos (a*w.arg) := by
    unfold powker
    rw [Complex.cpow_def_of_ne_zero hn,Complex.exp_re,Complex.norm_exp,Complex.mul_im]
    simp only [Complex.neg_im,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,Complex.log_im,neg_zero,mul_zero,zero_add]
    rw [show w.arg * -a= -(a*w.arg) by ring,Real.cos_neg]
  rw [he,mul_comm κ]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [←Real.cos_abs]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_mul,abs_of_nonneg (show 0≤a by norm_num [a])]
  unfold a
  nlinarith [Real.pi_pos]

lemma power_deriv (x : ℂ) (hx : 0<x.re) :
    HasDerivAt powker ((-(a:ℂ))*x^((-(a:ℂ))-1)) x := by
  have H := (hasDerivAt_id x).cpow_const (c:=-(a:ℂ)) (Complex.mem_slitPlane_iff.mpr (Or.inl hx))
  change HasDerivAt (fun y : ℂ=>y^(-(a:ℂ))) _ x
  simpa only [id_eq,mul_one] using H

lemma power_gap {u v : ℂ} {r : ℝ} (hr : 0<r) (hu : 0<u.re) (hv : 0<v.re) (hrU : r≤‖u‖)
    (hh : ‖u-v‖≤r/2) :
    ‖powker u-powker v‖≤4*‖u-v‖*r^(-a-1) := by
  let S := Metric.closedBall u (r/2) ∩ {x : ℂ | 0<x.re}
  have hC : Convex ℝ S := (convex_closedBall _ _).inter ((convex_Ioi (0:ℝ)).linear_preimage Complex.reCLM.toLinearMap)
  have huS : u∈S := ⟨by simp [Metric.mem_closedBall]; positivity,hu⟩
  have hvS : v∈S := ⟨by simpa [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hh,hv⟩
  have hf (x : ℂ) (hx : x∈S) := power_deriv x hx.2
  have H (x : ℂ) (hx : x∈S) : ‖deriv powker x‖≤4*r^(-a-1) := by
    have hn : x≠0 := by intro e; have h:=hx.2; change 0<x.re at h; rw [e,Complex.zero_re] at h; linarith
    have hxu : ‖x-u‖≤r/2 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hx.1
    have hxnorm : r/2≤‖x‖ := by linarith [norm_sub_le u x, norm_sub_rev u x, norm_add_le (u-x) x, show ‖u-x+x‖=‖u‖ by simp]
    rw [(hf x hx).deriv,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by norm_num [a] : 0≤a),
      show (-(a:ℂ))-1=(((-a-1):ℝ):ℂ) by push_cast; ring, norm_cpow_real x hn]
    have hn' := Real.rpow_le_rpow_of_nonpos (show 0<r/2 by positivity) hxnorm (by norm_num [a] : -a-1≤0)
    calc
      _ ≤ a*(r/2)^(-a-1) := mul_le_mul_of_nonneg_left hn' (by norm_num [a])
      _ = a*(2:ℝ)^(a+1)*r^(-a-1) := by
        rw [Real.div_rpow hr.le (by norm_num)]
        rw [show (2:ℝ)^(-a-1)=((2:ℝ)^(a+1))⁻¹ by rw [show -a-1= -(a+1) by ring,Real.rpow_neg (by norm_num)]]
        rw [div_inv_eq_mul]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
        have h : (2:ℝ)^(a+1)≤2^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [a])
        norm_num at h
        nlinarith [show 0≤(2:ℝ)^(a+1) by positivity,show a=3/4 from rfl]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℂ)
    (fun x hx=>(hf x hx).differentiableAt) H hC hvS huS
  simpa [mul_assoc,mul_comm,mul_left_comm] using h

-- The kernel's argument lies strictly in the right half-plane off its singularity.
def warg (z : ℂ) (u : Circ) : ℂ := 1-z*star (u:ℂ)
lemma u_mul_conj (u : Circ) : (u:ℂ)*star (u:ℂ)=1 := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.normSq_apply] <;> try ring
  have h := Complex.normSq_eq_norm_sq (u:ℂ)
  rw [circ_norm,one_pow,Complex.normSq_apply] at h
  nlinarith
lemma warg_norm (z : ℂ) (u : Circ) : ‖warg z u‖=‖z-(u:ℂ)‖ := by
  unfold warg
  rw [show 1-z*star (u:ℂ)= -((z-(u:ℂ))*star (u:ℂ)) by rw [sub_mul,u_mul_conj]; ring,norm_neg,norm_mul,norm_star,circ_norm,mul_one]
lemma warg_re (z : ℂ) (hz : z∈disk) (u : Circ) (hzu : z≠(u:ℂ)) :
    0<(warg z u).re := by
  let q := z*star (u:ℂ)
  have hq : ‖q‖≤1 := by simpa [q,norm_mul,norm_star,circ_norm] using (show ‖z‖≤1 from hz)
  have hqre : q.re≤1 := (Complex.re_le_norm _).trans hq
  unfold warg
  change 0<1-q.re
  by_contra! h
  have hre : q.re=1 := by linarith
  have H := Complex.normSq_eq_norm_sq q
  rw [Complex.normSq_apply,hre] at H
  have him : q.im=0 := by nlinarith [norm_nonneg q,sq_nonneg q.im]
  have he : q=1 := Complex.ext (by simpa) (by simpa)
  apply hzu
  calc
    z = (z*star (u:ℂ))*(u:ℂ) := by rw [mul_assoc,mul_comm (star (u:ℂ)) _,u_mul_conj,mul_one]
    _ = _ := by change q*(u:ℂ)=_; rw [he,one_mul]

def kernel (z : ℂ) (u : Circ) := powker (warg z u)
lemma kernel_norm (z : ℂ) (u : Circ) (hz : z≠(u:ℂ)) : ‖kernel z u‖=‖z-(u:ℂ)‖^(-a) := by
  unfold kernel
  rw [powker_norm,warg_norm]
  exact norm_ne_zero_iff.mp (by rw [warg_norm]; exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
lemma kernel_sector (z : ℂ) (hz : z∈disk) (u : Circ) (hzu : z≠(u:ℂ)) : κ*‖kernel z u‖≤(kernel z u).re :=
  powker_sector _ (warg_re z hz u hzu)
lemma kernel_gap (z w : ℂ) (hz : z∈disk) (hw : w∈disk) (u : Circ) {r : ℝ} (hr : 0<r)
    (hru : r≤‖z-(u:ℂ)‖) (h : ‖z-w‖≤r/2) :
    ‖kernel z u-kernel w u‖≤4*‖z-w‖*r^(-a-1) := by
  have hz' : z≠(u:ℂ) := by intro e; rw [e,sub_self,norm_zero] at hru; linarith
  have hw' : w≠(u:ℂ) := by intro e; rw [e] at h; linarith
  have he : ‖warg z u-warg w u‖=‖z-w‖ := by
    unfold warg
    rw [show 1-z*star (u:ℂ)-(1-w*star (u:ℂ))= -((z-w)*star (u:ℂ)) by ring,norm_neg,norm_mul,norm_star,circ_norm,mul_one]
  simpa [kernel,he] using power_gap hr (warg_re z hz u hz') (warg_re w hw u hw') (by rwa [warg_norm]) (by rwa [he])
end
end KMW

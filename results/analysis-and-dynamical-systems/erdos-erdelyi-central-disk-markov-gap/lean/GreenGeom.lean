import Base
import KernelEstimates
import Mathlib.Tactic.FieldSimp

noncomputable section
open Complex Real Polynomial Set Metric InnerProductSpace
namespace ErdosGap

def G (r : ℝ) (z : ℂ) : ℝ :=
    Real.log ‖z-star (z0 r)‖ - Real.log ‖z-z0 r‖

def exterior (r : ℝ) : Set ℂ := {z | 0<z.im ∧ eta r/2 < ‖z-z0 r‖}

def exteriorClosed (r : ℝ) : Set ℂ := {z | 0≤z.im ∧ eta r/2 ≤ ‖z-z0 r‖}

lemma ext_open (r:ℝ) : IsOpen (exterior r) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt continuous_const (show Continuous (fun z:ℂ => ‖z-z0 r‖) by fun_prop))

lemma ext_closed (r:ℝ) : IsClosed (exteriorClosed r) :=
  (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_const (show Continuous (fun z:ℂ => ‖z-z0 r‖) by fun_prop))

lemma ext_closure (r:ℝ) : closure (exterior r) ⊆ exteriorClosed r :=
  closure_minimal (fun _ hz => ⟨hz.1.le,hz.2.le⟩) (ext_closed r)

lemma ext_boundary {r:ℝ} {z:ℂ} (hz:z∈closure (exterior r)) (hnot:z∉exterior r) :
    z.im=0 ∨ ‖z-z0 r‖=eta r/2 := by
  have hz' := ext_closure r hz
  by_contra! h
  exact hnot ⟨lt_of_le_of_ne hz'.1 h.1.symm,lt_of_le_of_ne hz'.2 h.2.symm⟩

lemma z0star_im (r:ℝ) : (star (z0 r)).im = -eta r := by simp [z0,center]
lemma z0star_re (r:ℝ) : (star (z0 r)).re = Real.pi/2 := by simp [z0,center]
lemma z0diff (r:ℝ) : z0 r - star (z0 r) = (2*eta r : ℝ)*I := by
  apply Complex.ext <;> simp [z0,center] <;> ring
lemma z0diff_norm {r:ℝ} (hr:0<r) : ‖z0 r-star (z0 r)‖=2*eta r := by
  rw [z0diff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by unfold eta; positivity),Complex.norm_I,mul_one]

lemma norm_pos_ext {r:ℝ} (hr:0<r) {z:ℂ} (hz:z∈exteriorClosed r) :
    0<‖z-z0 r‖ ∧ 0<‖z-star (z0 r)‖ := by
  have hη : 0<eta r := by unfold eta; linarith
  refine ⟨lt_of_lt_of_le (by positivity : 0<eta r/2) hz.2,?_⟩
  have he : 0 < (z-star (z0 r)).im := by
    rw [Complex.sub_im,z0star_im]; linarith [hz.1]
  exact (lt_of_lt_of_le (by rw [abs_of_pos he]; exact he) (Complex.abs_im_le_norm _))

lemma G_harm {r:ℝ} (hr:0<r) : HarmonicOnNhd (G r) (exterior r) := by
  intro z hz
  have hz' : z∈exteriorClosed r := ⟨hz.1.le, hz.2.le⟩
  obtain ⟨h1,h2⟩ := norm_pos_ext hr hz'
  unfold G
  apply HarmonicAt.sub
  · exact (show AnalyticAt ℂ (fun w : ℂ => w-star (z0 r)) z by fun_prop).harmonicAt_log_norm (norm_pos_iff.mp h2)
  · exact (show AnalyticAt ℂ (fun w : ℂ => w-z0 r) z by fun_prop).harmonicAt_log_norm (norm_pos_iff.mp h1)

lemma G_cont {r:ℝ} (hr:0<r) : ContinuousOn (G r) (exteriorClosed r) := by
  unfold G
  apply ContinuousOn.sub
  · exact (show ContinuousOn (fun z : ℂ => ‖z-star (z0 r)‖) (exteriorClosed r) by fun_prop).log (fun z hz => (norm_pos_ext hr hz).2.ne')
  · exact (show ContinuousOn (fun z : ℂ => ‖z-z0 r‖) (exteriorClosed r) by fun_prop).log (fun z hz => (norm_pos_ext hr hz).1.ne')

lemma G_ratio {r:ℝ} (hr:0<r) {z:ℂ} (hz:z∈exteriorClosed r) :
    G r z = Real.log (‖z-star (z0 r)‖/‖z-z0 r‖) := by
  obtain ⟨h1,h2⟩ := norm_pos_ext hr hz
  rw [Real.log_div h2.ne' h1.ne']; rfl

lemma G_real {r:ℝ} (hr:0<r) {z:ℂ} (hz:z∈exteriorClosed r) (h0:z.im=0) : G r z=0 := by
  have he : ‖z-star (z0 r)‖=‖z-z0 r‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,z0star_re,z0star_im,h0]
    simp [z0,center] <;> ring
  unfold G; rw [he,sub_self]

lemma G_circle {r:ℝ} (hr:0<r) {z:ℂ} (hz:z∈exteriorClosed r)
    (hc:‖z-z0 r‖=eta r/2) : G r z≤Real.log 5 := by
  have hη : 0<eta r := by unfold eta; linarith
  obtain ⟨h1,h2⟩ := norm_pos_ext hr hz
  have ht := norm_add_le (z-z0 r) (z0 r-star (z0 r))
  rw [show z-z0 r+(z0 r-star (z0 r))=z-star (z0 r) by ring,hc,z0diff_norm hr] at ht
  rw [G_ratio hr hz]
  apply Real.log_le_log (div_pos h2 h1)
  rw [div_le_iff₀ h1,hc]
  linarith

lemma G_decay {r:ℝ} (hr:0<r) {z:ℂ} (hz:z∈exteriorClosed r) :
    G r z ≤ 2*eta r/‖z-z0 r‖ := by
  obtain ⟨h1,h2⟩ := norm_pos_ext hr hz
  have ht := norm_add_le (z-z0 r) (z0 r-star (z0 r))
  rw [show z-z0 r+(z0 r-star (z0 r))=z-star (z0 r) by ring,z0diff_norm hr] at ht
  rw [G_ratio hr hz]
  calc
    _ ≤ ‖z-star (z0 r)‖/‖z-z0 r‖ - 1 := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    _ ≤ (‖z-z0 r‖+2*eta r)/‖z-z0 r‖ - 1 := sub_le_sub_right (div_le_div_of_nonneg_right ht h1.le) _
    _ = _ := by field_simp; ring

lemma G_formula {r:ℝ} (hr:0<r) {z:ℂ} (hz:z∈exteriorClosed r) :
    G r z=Real.log (1+4*eta r*z.im/((z.re-Real.pi/2)^2+(z.im-eta r)^2))/2 := by
  obtain ⟨h1,h2⟩ := norm_pos_ext hr hz
  have hm : ‖z-z0 r‖^2=(z.re-Real.pi/2)^2+(z.im-eta r)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [z0,center] <;> ring
  have hp : ‖z-star (z0 r)‖^2=(z.re-Real.pi/2)^2+(z.im+eta r)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [z0,center] <;> ring
  have H : 1+4*eta r*z.im/‖z-z0 r‖^2 = ‖z-star (z0 r)‖^2 / ‖z-z0 r‖^2 := by
    calc
      _ = (‖z-z0 r‖^2+4*eta r*z.im)/‖z-z0 r‖^2 := by rw [add_div,div_self (pow_ne_zero _ h1.ne')]
      _ = _ := by congr 1; rw [hm,hp]; ring
  rw [← hm,H,Real.log_div (pow_ne_zero 2 h2.ne') (pow_ne_zero 2 h1.ne'),Real.log_pow,Real.log_pow]
  unfold G; ring

lemma near_exterior {r:ℝ} (hr:0<r) {z:ℂ} (hy:0<z.im) (hy':z.im≤eta r/4) : z∈exterior r := by
  have hη : 0<eta r := by unfold eta; linarith
  refine ⟨hy,?_⟩
  have hi := Complex.abs_im_le_norm (z-z0 r)
  rw [Complex.sub_im] at hi
  have he : (z0 r).im=eta r := by simp [z0,center]
  rw [he,abs_of_neg (by linarith : z.im-eta r<0)] at hi
  linarith

lemma G_near_lower {r:ℝ} (hr:0<r) (hr1:r<1) {z:ℂ}
    (hx:-1≤z.re) (hx':z.re≤Real.pi+1) (hy:0<z.im) (hy':z.im≤eta r/4) :
    eta r*z.im/10≤G r z := by
  have hz := near_exterior hr hy hy'
  have hz' : z∈exteriorClosed r := ⟨hz.1.le,hz.2.le⟩
  rw [G_formula hr hz']
  apply KernelEstimates.green (by unfold eta; positivity) (by unfold eta; linarith) hx hx' hy.le hy'
end ErdosGap

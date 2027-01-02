import Parameters
import Radial
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
open Set Filter MeasureTheory Topology
open scoped Classical
namespace AV

def rot (x : ℝ) : ℂ := Complex.exp (Complex.I*x)
def atom (j : ℕ) (z : ℂ) : ℂ := A (δ j) (ε j) (rot (-θ j) * z)
def symbol (z : ℂ) : ℂ := ∑' j, atom j z
def sample (r t : ℝ) : ℂ := (r:ℂ) * rot t

theorem rot_norm (t : ℝ) : ‖rot t‖=1 := by
  unfold rot; rw [mul_comm,Complex.norm_exp_ofReal_mul_I]
theorem rot_add (s t : ℝ) : rot (s+t)=rot s*rot t := by
  unfold rot; rw [Complex.ofReal_add,mul_add,Complex.exp_add]
theorem atom_zero (j : ℕ) : atom j 0=0 := by simp [atom,A]
theorem symbol_zero : symbol 0=0 := by simp [symbol,atom_zero]
theorem norm_rot_mul (t : ℝ) (z : ℂ) : ‖rot t*z‖=‖z‖ := by rw [norm_mul,rot_norm,one_mul]
theorem sample_norm {r : ℝ} (hr : 0≤r) (t : ℝ) : ‖sample r t‖=r := by
  rw [sample,norm_mul,rot_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
theorem rotate_sample (j : ℕ) (r t : ℝ) : rot (-θ j)*sample r t = sample r (t-θ j) := by
  rw [sample,sample,sub_eq_neg_add,rot_add]; ring
theorem atom_height (j : ℕ) {z : ℂ} (hz : ‖z‖≤1) : ‖atom j z‖≤n j := by
  unfold atom
  rw [← log_ratio j]
  exact radial_norm268 (by rwa [norm_rot_mul]) (ε_pos j) (ε_lt_δ j).le (δ_lt_one j).le

theorem atom_diff (j : ℕ) : DifferentiableOn ℂ (atom j) (Metric.ball 0 1) := by
  unfold atom A
  have ha (s : ℝ) (hs : 0<s) (h1 : s≤1) :
      DifferentiableOn ℂ (fun z : ℂ => Complex.log (1-(1-(s:ℂ))*(rot (-θ j)*z))) (Metric.ball 0 1) := by
    apply DifferentiableOn.clog (by fun_prop)
    intro z hz
    have hh : ‖z‖≤1 := (by simpa [Metric.mem_ball,dist_zero_right] using hz : ‖z‖<1).le
    apply Complex.mem_slitPlane_iff.mpr
    left
    exact hs.trans_le (lower268 (by rwa [norm_rot_mul]) hs h1).1
  exact (ha _ (δ_pos j) (δ_lt_one j).le).sub (ha _ (ε_pos j) (ε_lt_one j).le)

theorem atom_compact (j : ℕ) {R : ℝ} (hR : R<1) {z : ℂ} (hz : ‖z‖≤R) :
    ‖atom j z‖≤(2/(1-R))*δ j := by
  have hh : ‖rot (-θ j)*z‖≤1 := by rw [norm_rot_mul]; linarith
  have hp : 1-R≤‖1-rot (-θ j)*z‖ := by
    have h := norm_sub_norm_le (1:ℂ) (rot (-θ j)*z)
    rw [norm_one,norm_rot_mul] at h
    linarith
  unfold atom
  refine (radial_tail268 hh (ε_pos j) (ε_lt_δ j).le (δ_lt_one j).le (lt_of_lt_of_le (by linarith) hp)).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by linarith) hp) (δ_pos j).le

theorem symbol_diff : DifferentiableOn ℂ symbol (Metric.ball 0 1) := by
  intro z hz
  have hz' : ‖z‖<1 := by simpa [Metric.mem_ball,dist_zero_right] using hz
  let R : ℝ := (‖z‖+1)/2
  have hr : R<1 := by dsimp [R]; linarith
  have hh : z∈Metric.ball (0:ℂ) R := by simp [Metric.mem_ball,dist_zero_right,R]; linarith
  have hd : DifferentiableOn ℂ symbol (Metric.ball 0 R) := by
    apply Complex.differentiableOn_tsum_of_summable_norm (summable_delta.mul_left (2/(1-R)))
    · intro i
      exact (atom_diff i).mono (Metric.ball_subset_ball hr.le)
    · exact Metric.isOpen_ball
    · intro i w hw
      exact atom_compact i hr (by exact le_of_lt (by simpa [Metric.mem_ball,dist_zero_right] using hw : ‖w‖<R))
  exact ((hd z hh).differentiableAt (Metric.isOpen_ball.mem_nhds hh)).differentiableWithinAt

theorem sample_chord {r x : ℝ} (hr : 0≤r) (h1 : r≤1) (hx : |x|≤Real.pi+1/2) :
    |x|/6 ≤ ‖1-sample r x‖ := by
  have h := chord268 hx
  have h' : (1-r)≤‖1-sample r x‖ := by
    simpa [sample_norm hr,norm_one] using (norm_sub_norm_le (1:ℂ) (sample r x))
  have hs : (1:ℂ)-rot x = (1-sample r x) - ((1-r:ℝ):ℂ)*rot x := by
    unfold sample; push_cast; ring
  change |x|/3≤‖1-rot x‖ at h
  rw [hs] at h
  have h'' := norm_sub_le (1-sample r x) (((1-r:ℝ):ℂ)*rot x)
  rw [norm_mul,rot_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1)] at h''
  linarith

theorem atom_tail (j : ℕ) {r t d : ℝ} (hr : 0≤r) (h1 : r≤1)
    (ht : t∈Icc (-Real.pi) Real.pi) (hd : 0<d) (hdt : d≤|t-θ j|) :
    ‖atom j (sample r t)‖≤12*δ j/d := by
  have hx : |t-θ j|≤Real.pi+1/2 := abs_le.mpr ⟨by linarith [ht.1,θ_le j],by linarith [ht.2,θ_pos j]⟩
  have hch := sample_chord hr h1 hx
  have hh : ‖sample r (t-θ j)‖≤1 := by rwa [sample_norm hr]
  have hpos : 0<‖1-sample r (t-θ j)‖ := by linarith
  unfold atom
  rw [rotate_sample]
  refine (radial_tail268 hh (ε_pos j) (ε_lt_δ j).le (δ_lt_one j).le hpos).trans ?_
  calc (2/‖1-sample r (t-θ j)‖)*δ j ≤ (2/(d/6))*δ j := by
        apply mul_le_mul_of_nonneg_right _ (δ_pos j).le
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    _ = _ := by ring

theorem off_E_dist {j : ℕ} {t : ℝ} (h : t∉E j) : D j≤|t-θ j| := by
  by_contra! h'
  apply h
  have hh := abs_lt.mp h'
  change θ j-D j<t ∧ t<θ j+D j
  constructor <;> linarith

theorem off_E_bound (j : ℕ) {r t : ℝ} (hr : 0≤r) (h1 : r≤1)
    (ht : t∈Icc (-Real.pi) Real.pi) (he : t∉E j) :
    ‖atom j (sample r t)‖≤12*(δ j/D j) := by
  simpa [mul_div_assoc] using atom_tail j hr h1 ht (D_pos j) (off_E_dist he)
end AV

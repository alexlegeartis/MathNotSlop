import Dihedral
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open scoped BigOperators Real InnerProductSpace
open Set Function
namespace Bacher
noncomputable section

def unit (a : ℝ) : ℂ := ⟨Real.cos a,Real.sin a⟩
theorem unit_re (a : ℝ) : (unit a).re=Real.cos a := rfl
theorem unit_im (a : ℝ) : (unit a).im=Real.sin a := rfl
@[simp] theorem unit_zero : unit 0=1 := by apply Complex.ext <;> simp [unit]
theorem unit_add (a b : ℝ) : unit (a+b)=unit a*unit b := by
  apply Complex.ext <;> simp [unit,Real.cos_add,Real.sin_add,Complex.mul_re,Complex.mul_im] <;> ring

theorem unit_neg (a : ℝ) : unit (-a)=star (unit a) := by apply Complex.ext <;> simp [unit]
theorem unit_pi : unit Real.pi=-1 := by apply Complex.ext <;> simp [unit]
theorem unit_norm (a : ℝ) : ‖unit a‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply,unit_re,unit_im]
  nlinarith [Real.sin_sq_add_cos_sq a]
theorem unit_inner (a b : ℝ) : ⟪unit a,unit b⟫_ℝ=Real.cos (b-a) := by
  simp [Complex.inner,Complex.mul_re,unit,Real.cos_sub]

def θ (n : ℕ) : ℝ := Real.pi/n
def step (n : ℕ) (j : ℤ) : ℝ := 2*(j:ℝ)*θ n
def normal (n : ℕ) (j : ℤ) : ℂ := unit (step n j)
def middle (n : ℕ) (j : ℤ) : ℂ := unit (step n j+θ n)
def radius (n : ℕ) : ℝ := (Real.cos (θ n))⁻¹

theorem theta_pos {n : ℕ} (hn : 0<n) : 0<θ n := div_pos Real.pi_pos (by exact_mod_cast hn)
theorem theta_lt_half_pi {n : ℕ} (hn : 2<n) : θ n<Real.pi/2 := by
  unfold θ
  have hn' : (2:ℝ)<n := by exact_mod_cast hn
  apply (div_lt_iff₀ (show 0<(n:ℝ) by linarith)).mpr
  nlinarith [mul_pos (sub_pos.mpr hn') Real.pi_pos]
theorem theta_cos_pos {n : ℕ} (hn : 2<n) : 0<Real.cos (θ n) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [theta_pos (by omega : 0<n),Real.pi_pos],theta_lt_half_pi hn⟩
theorem theta_cos_lt_one {n : ℕ} (hn : 2<n) : Real.cos (θ n)<1 := by
  rw [← Real.cos_zero]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [theta_lt_half_pi hn,Real.pi_pos]) (theta_pos (by omega))
theorem radius_gt_one {n : ℕ} (hn : 2<n) : 1<radius n := by
  unfold radius
  exact (one_lt_inv₀ (theta_cos_pos hn)).2 (theta_cos_lt_one hn)
theorem radius_mul_cos {n : ℕ} (hn : 2<n) : radius n*Real.cos (θ n)=1 := inv_mul_cancel₀ (theta_cos_pos hn).ne'
theorem step_add (n : ℕ) (i j : ℤ) : step n (i+j)=step n i+step n j := by simp [step,Int.cast_add]; ring
theorem step_neg (n : ℕ) (j : ℤ) : step n (-j)= -step n j := by simp [step]
theorem step_period {n : ℕ} (hn : 0<n) (j : ℤ) : step n (j%(n:ℤ))+(j/(n:ℤ):ℤ)*(2*Real.pi)=step n j := by
  have h := Int.emod_add_mul_ediv j (n:ℤ)
  have he : ((j%(n:ℤ):ℤ):ℝ)+(n:ℝ)*((j/(n:ℤ):ℤ):ℝ)=(j:ℝ) := by exact_mod_cast h
  unfold step θ
  field_simp [show (n:ℝ)≠0 by positivity]
  nlinarith [he]

theorem normal_mod {n : ℕ} (hn : 0<n) (j : ℤ) : normal n (j%(n:ℤ))=normal n j := by
  have H := step_period hn j
  change unit (step n (j%(n:ℤ)))=unit (step n j)
  rw [← H]
  apply Complex.ext <;> simp [unit,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]
theorem middle_mod {n : ℕ} (hn : 0<n) (j : ℤ) : middle n (j%(n:ℤ))=middle n j := by
  have H := step_period hn j
  change unit (step n (j%(n:ℤ))+θ n)=unit (step n j+θ n)
  rw [← H,add_right_comm]
  apply Complex.ext <;> simp [unit,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]
theorem normal_mul (n : ℕ) (i j : ℤ) : normal n i*normal n j=normal n (i+j) := by simp [normal,step_add,unit_add]
theorem normal_mul_middle (n : ℕ) (i j : ℤ) : normal n i*middle n j=middle n (i+j) := by
  unfold normal middle
  rw [← unit_add,step_add,add_assoc]
theorem normal_zero (n : ℕ) : normal n 0=1 := by simp [normal,step]
theorem normal_neg (n : ℕ) (i : ℤ) : normal n (-i)=star (normal n i) := by rw [normal,step_neg,unit_neg]; rfl
theorem normal_norm (n : ℕ) (j : ℤ) : ‖normal n j‖=1 := unit_norm _
theorem middle_norm (n : ℕ) (j : ℤ) : ‖middle n j‖=1 := unit_norm _
theorem middle_conj (n : ℕ) (i : ℤ) : star (middle n i)=middle n (-i-1) := by
  unfold middle
  rw [← unit_neg]
  congr 1
  simp [step,sub_eq_add_neg,Int.cast_add]; ring

theorem normal_half (n : ℕ) (hn : 0<n) (hEven : Even n) (i : ℤ) :
    normal n (i+(n/2:ℕ))= -normal n i := by
  obtain ⟨q,hq⟩ := hEven
  have he : n/2=q := by omega
  have hs : step n (q:ℤ)=Real.pi := by
    unfold step θ
    rw [hq]; push_cast
    have hq' : (q:ℝ)≠0 := by exact_mod_cast (show q≠0 by omega)
    field_simp <;> ring
  rw [he,← normal_mul]; change normal n i*unit (step n (q:ℤ))= -normal n i; rw [hs,unit_pi,mul_neg,mul_one]

/-- All midpoint directions have unique nearest two normals. The weak
bound below follows by reducing an integer index modulo n and using
cosine monotonicity on [0,π]. -/
theorem regular_cos_bound {n : ℕ} (hn : 2<n) (j : ℤ) : Real.cos (step n j-θ n)≤Real.cos (θ n) := by
  let r := j%(n:ℤ)
  have hnp : (0:ℤ)<n := by exact_mod_cast (show 0<n by omega)
  have hr0 : 0≤r := Int.emod_nonneg _ hnp.ne'
  have hrn : r<n := Int.emod_lt_of_pos _ hnp
  have hper := step_period (show 0<n by omega) j
  have he : step n j-θ n=(step n r-θ n)+(j/(n:ℤ):ℤ)*(2*Real.pi) := by dsimp [r]; linarith
  rw [he,Real.cos_add_int_mul_two_pi]
  by_cases hrz : r=0
  · simp [hrz,step,Real.cos_neg]
  have hr1 : (1:ℝ)≤r := by exact_mod_cast (show (1:ℤ)≤r by omega)
  have hrn' : (r:ℝ)≤(n:ℝ)-1 := by exact_mod_cast (show r≤(n:ℤ)-1 by omega)
  have hθ : 0<θ n := theta_pos (by omega)
  have hNθ : (n:ℝ)*θ n=Real.pi := by unfold θ; field_simp [show (n:ℝ)≠0 by positivity]
  have hlo : θ n≤step n r-θ n := by unfold step; nlinarith
  have hhi : step n r-θ n≤2*Real.pi-θ n := by unfold step; nlinarith
  by_cases hle : step n r-θ n≤Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hθ.le hle hlo
  · have H : Real.cos (step n r-θ n)=Real.cos (2*Real.pi-(step n r-θ n)) := by
      rw [show 2*Real.pi-(step n r-θ n)= -(step n r-θ n-2*Real.pi) by ring,Real.cos_neg,Real.cos_sub_two_pi]
    rw [H]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith) (by linarith)

theorem n_inner_w_bound {n : ℕ} (hn : 2<n) (i j : ℤ) :
    ⟪middle n i,normal n j⟫_ℝ≤Real.cos (θ n) := by
  rw [middle,normal,unit_inner]
  have he : step n j-(step n i+θ n)=step n (j-i)-θ n := by simp [step,Int.cast_sub]; ring
  rw [he]
  exact regular_cos_bound hn _

theorem n_midpoint (n : ℕ) (j : ℤ) : normal n j+normal n (j+1)=(2*Real.cos (θ n):ℝ)•middle n j := by
  let a := step n j+θ n
  have h1 : normal n j=unit a*unit (-θ n) := by rw [← unit_add]; unfold normal a; congr 1; ring
  have h2 : normal n (j+1)=unit a*unit (θ n) := by
    rw [← unit_add]; unfold normal a; congr 1; simp [step,Int.cast_add]; ring
  have hs : unit (-θ n)+unit (θ n)=((2*Real.cos (θ n):ℝ):ℂ) := by
    apply Complex.ext
    · change Real.cos (-θ n)+Real.cos (θ n)=2*Real.cos (θ n); rw [Real.cos_neg]; ring
    · change Real.sin (-θ n)+Real.sin (θ n)=0; simp
  rw [h1,h2,← mul_add,hs]
  change unit a*((2*Real.cos (θ n):ℝ):ℂ)=_
  rw [mul_comm,← Complex.real_smul]
  rfl
end
end Bacher

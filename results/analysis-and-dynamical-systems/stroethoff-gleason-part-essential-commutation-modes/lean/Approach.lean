import Atom
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
open Set Filter Topology Complex
noncomputable section
namespace Stroethoff
def u (n:ℕ) : ℂ := (Real.pi : ℂ) * n * I
def zn (ζ:ℂ) (n:ℕ) : ℂ := ζ * (u n/(1+u n))
lemma u_re (n:ℕ) : (u n).re=0 := by simp [u,Complex.mul_re]
lemma u_im (n:ℕ) : (u n).im=Real.pi*n := by simp [u,Complex.mul_im,Complex.mul_re]
lemma u_denom (n:ℕ) : 1+u n≠0 := by
  intro H; have J:=congrArg Complex.re H; simp [u_re] at J
lemma zn_mem {ζ:ℂ} (hζ:‖ζ‖=1) (n:ℕ) : zn ζ n ∈ D := by
  rw [mem_D,zn,norm_mul,hζ,one_mul,norm_div]
  have H : ‖u n‖^2 < ‖1+u n‖^2 := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im,u_re]
    nlinarith
  exact (div_lt_one (norm_pos_iff.mpr (u_denom n))).2 (by
    by_contra! h; exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) h 2)) H)
lemma zn_cayley {ζ:ℂ} (hζ:‖ζ‖=1) (n:ℕ) : cayley ζ (zn ζ n)=1+2*u n := by
  have h0 : ζ≠0 := by intro h; simp [h] at hζ
  have hs := sub_ne hζ (zn_mem hζ n)
  unfold cayley zn
  field_simp [u_denom n, h0] at *
  <;> ring
lemma zn_atom {ζ:ℂ} (hζ:‖ζ‖=1) (n:ℕ) : atom ζ (zn ζ n)=Complex.exp (-1) := by
  rw [atom,zn_cayley hζ]
  have E : -(1+2*u n)= -1 - (n:ℂ)*(2*Real.pi*I) := by unfold u; ring
  rw [E,Complex.exp_sub,Complex.exp_nat_mul_two_pi_mul_I,div_one]
lemma zn_gap {ζ:ℂ} (hζ:‖ζ‖=1) (n:ℕ) :
    1-‖zn ζ n‖^2=‖ζ-zn ζ n‖^2 := by
  have he := congrArg Complex.re (zn_cayley hζ n)
  rw [cayley_re (sub_ne hζ (zn_mem hζ n)),hζ] at he
  simp [Complex.mul_re,u_re] at he
  have h := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne hζ (zn_mem hζ n)))
  simpa using (div_eq_iff h).1 he
lemma zn_deriv {ζ:ℂ} (hζ:‖ζ‖=1) (n:ℕ) :
    (1-‖zn ζ n‖^2)*‖deriv (atom ζ) (zn ζ n)‖ = 2*Real.exp (-1) := by
  rw [atom_deriv_norm hζ (zn_mem hζ n),zn_atom hζ n,Complex.norm_exp,Complex.neg_re,Complex.one_re,zn_gap hζ n]
  have H : ‖ζ-zn ζ n‖^2≠0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne hζ (zn_mem hζ n)))
  field_simp [H]
  exact div_self (norm_ne_zero_iff.mpr (sub_ne hζ (zn_mem hζ n)))
lemma zn_lim (ζ:ℂ) : Tendsto (zn ζ) atTop (𝓝 ζ) := by
  have hL : Tendsto (fun n:ℕ=>‖1+u n‖) atTop atTop := by
    apply tendsto_atTop_mono' _ (Eventually.of_forall fun n=>?_)
      (tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos)
    calc
      Real.pi*n = |(1+u n).im| := by rw [Complex.add_im,Complex.one_im,zero_add,u_im,abs_of_nonneg (by positivity)]
      _ ≤ ‖1+u n‖ := Complex.abs_im_le_norm _
  have hI : Tendsto (fun n:ℕ=>(1+u n)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_inv,Function.comp_def] using tendsto_inv_atTop_zero.comp hL
  have hq : Tendsto (fun n:ℕ=>1-(1+u n)⁻¹) atTop (𝓝 (1:ℂ)) := by simpa using tendsto_const_nhds.sub hI
  have he (n:ℕ) : u n/(1+u n)=1-(1+u n)⁻¹ := by field_simp [u_denom n]; ring
  have eq : zn ζ = (fun n=>ζ*(1-(1+u n)⁻¹)) := by funext n; rw [zn,he]
  rw [eq]; simpa using hq.const_mul ζ
end Stroethoff

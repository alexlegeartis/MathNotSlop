import Circle
open scoped BigOperators Real InnerProductSpace
open Set Function
namespace Bacher
noncomputable section

theorem step_nonneg_lt_two_pi {n : ℕ} (hn : 0<n) {i : ℤ} (hi : 0 ≤ i) (hil : i < n) :
    0≤step n i ∧ step n i<2*Real.pi := by
  have hθ := theta_pos hn
  have hNθ : (n:ℝ)*θ n=Real.pi := by unfold θ; field_simp [show (n:ℝ)≠0 by positivity]
  have hi' : (0:ℝ)≤ i := by exact_mod_cast hi
  have hil' : (i:ℝ)<n := by exact_mod_cast hil
  unfold step
  constructor <;> nlinarith [mul_lt_mul_of_pos_right hil' hθ]

theorem unit_angle_eq_of_bounded {a b : ℝ} (ha : 0≤a ∧ a<2*Real.pi) (hb : 0≤b ∧ b<2*Real.pi)
    (he : unit a=unit b) : a=b := by
  have hc : Real.cos (b-a)=1 := by
    rw [← unit_inner,← he,real_inner_self_eq_norm_sq,unit_norm]; norm_num
  have hzero := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith : -(2*Real.pi)<b-a) (by linarith : b-a<2*Real.pi)).mp hc
  linarith

theorem normal_index_eq {n : ℕ} (hn : 0<n) {i j : ℤ} (hi : 0 ≤ i ∧ i < n) (hj : 0 ≤ j ∧ j < n)
    (he : normal n i=normal n j) : i=j := by
  have H := unit_angle_eq_of_bounded (step_nonneg_lt_two_pi hn hi.1 hi.2) (step_nonneg_lt_two_pi hn hj.1 hj.2) he
  have hθ := theta_pos hn
  unfold step at H
  have H' : (i:ℝ)=(j:ℝ) := by
    have H' : ((i:ℝ)-(j:ℝ))*θ n=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp H').resolve_right hθ.ne')
  exact_mod_cast H'

theorem normal_eq_mod {n : ℕ} (hn : 0<n) (i j : ℤ) :
    normal n i=normal n j ↔ i%(n:ℤ)=j%(n:ℤ) := by
  rw [← normal_mod hn i,← normal_mod hn j]
  have hnp : (0:ℤ)<n := by exact_mod_cast hn
  exact ⟨normal_index_eq hn ⟨Int.emod_nonneg _ hnp.ne',Int.emod_lt_of_pos _ hnp⟩
    ⟨Int.emod_nonneg _ hnp.ne',Int.emod_lt_of_pos _ hnp⟩,fun h=>by rw [h]⟩

theorem middle_eq_mod {n : ℕ} (hn : 0<n) (i j : ℤ) :
    middle n i=middle n j ↔ i%(n:ℤ)=j%(n:ℤ) := by
  have he (k : ℤ) : middle n k=normal n k*unit (θ n) := unit_add _ _
  have hne : unit (θ n)≠0 := by intro h; have H:=unit_norm (θ n); rw [h,norm_zero] at H; norm_num at H
  rw [he,he,← normal_eq_mod hn i j]
  exact ⟨mul_right_cancel₀ hne,fun h=>by rw [h]⟩

theorem normal_fin_injective {n : ℕ} (hn : 0<n) : Injective (fun i : Fin n=>normal n (i.val:ℤ)) := by
  intro i j h
  apply Fin.ext
  have he := normal_index_eq hn (i:=i.val) (j:=j.val) ⟨by positivity,by exact_mod_cast i.is_lt⟩ ⟨by positivity,by exact_mod_cast j.is_lt⟩ h
  exact_mod_cast he

theorem middle_fin_injective {n : ℕ} (hn : 0<n) : Injective (fun i : Fin n=>middle n (i.val:ℤ)) := by
  intro i j h
  apply Fin.ext
  have he := (middle_eq_mod hn (i.val:ℤ) (j.val:ℤ)).mp h
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.is_lt),Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.is_lt)] at he
  exact_mod_cast he

theorem normal_one_im_pos {n : ℕ} (hn : 2<n) : 0<(normal n 1).im := by
  change 0<Real.sin (step n 1)
  have hθ:=theta_pos (by omega : 0<n)
  have hθ2:=theta_lt_half_pi hn
  apply Real.sin_pos_of_pos_of_lt_pi <;> simp [step] <;> linarith
end
end Bacher

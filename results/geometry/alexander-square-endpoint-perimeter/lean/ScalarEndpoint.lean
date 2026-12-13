import Envelope
open Set
namespace Alexander

theorem arcsin_p : Real.arcsin p = Real.pi/4 := by
  rw [show p=Real.sin (Real.pi/4) from Real.sin_pi_div_four.symm]
  exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem arcsin_comp_c (k : ℝ) (hk : 0 ≤ k) :
    Real.arcsin (c k) = Real.pi/2-Real.arcsin k := by
  rw [c, ← Real.cos_arcsin, ← Real.sin_pi_div_two_sub]
  exact Real.arcsin_sin (by linarith [Real.arcsin_le_pi_div_two k,Real.pi_pos])
    (by linarith [Real.arcsin_nonneg.2 hk])

theorem p_mem : p ∈ Ico (0:ℝ) 1 :=
  ⟨p_nonneg, (sq_lt_sq₀ p_nonneg (by norm_num)).1 (by rw [p_sq]; norm_num)⟩

theorem cap_mem {k : ℝ} (hk : 0<k) (hk' : k≤1/2) :
    c k ∈ Ico (0:ℝ) 1 ∧ p ≤ c k := by
  have hc : 0≤c k := Real.sqrt_nonneg _
  have hc2 : c k ^ 2 = 1-k^2 := Real.sq_sqrt (by nlinarith)
  refine ⟨⟨hc, (sq_lt_sq₀ hc (by norm_num)).1 (by rw [hc2]; nlinarith)⟩, ?_⟩
  apply (sq_le_sq₀ p_nonneg hc).1
  rw [p_sq,hc2]
  nlinarith

theorem cap_equals_env (R k : ℝ) :
    capDiff R k = envelope p (c k) 0 (Real.pi+2*Real.arcsin k) R := by
  simp [capDiff,envelope]
  ring

theorem cap_turn {k r x : ℝ} (hk : 0<k) (hk' : k≤1/2)
    (hr : 0≤r) (hrx : r≤x) (hx : x≤1) (hrv : 0≤capDiff r k)
    (hinit : r=0 → 0 ≤ 8*p-(Real.pi+2*Real.arcsin k+2*c k)) :
    0 ≤ capDiff x k := by
  obtain ⟨hc,hpc⟩ := cap_mem hk hk'
  rw [cap_equals_env] at hrv ⊢
  refine env_turn p_mem hc (by simp) p_nonneg ?_ ?_ ?_ hr hrx hx hrv ?_
  · exact hpc
  · have H := pow_le_pow_left₀ p_nonneg hpc 2
    simpa using mul_nonneg (pow_nonneg hc.1 3) (sub_nonneg.2 H)
  · simp [envelope,arcsin_p,arcsin_comp_c k hk.le]
    ring
  · intro h
    simp [envD,rad]
    linarith [hinit h]

theorem cap29 {x : ℝ} (hx₀ : 0≤x) (hx₁ : x≤1) : 0≤capDiff x (29/100) :=
  cap_turn (by norm_num) (by norm_num) le_rfl hx₀ hx₁ (by simp [capDiff]) (fun _ => cap_initial29.le)

theorem cap40 {x : ℝ} (hx₀ : (9:ℝ)/10≤x) (hx₁ : x≤1) : 0≤capDiff x (2/5) :=
  cap_turn (by norm_num) (by norm_num) (by norm_num) hx₀ hx₁ (by linarith [cap_value_nineTenths]) (by norm_num)

theorem cap45 {x : ℝ} (hx₀ : (99:ℝ)/100≤x) (hx₁ : x≤1) : 0≤capDiff x (9/20) :=
  cap_turn (by norm_num) (by norm_num) (by norm_num) hx₀ hx₁ (by linarith [cap_value_ninetyNine]) (by norm_num)

theorem arcsin_d : Real.arcsin d = (Real.pi+2*Real.arcsin (2/5))/8 := by
  have h₀ : 0 ≤ Real.arcsin (2/5:ℝ) := Real.arcsin_nonneg.2 (by norm_num)
  unfold d
  exact Real.arcsin_sin (by linarith [Real.pi_pos])
    (by linarith [Real.arcsin_le_pi_div_two (2/5),Real.pi_pos])

theorem one_site40 {x : ℝ} (hx₀ : 0≤x) (hx₁ : x≤1) :
    2*Real.arcsin (c (2/5)*x)+8*Real.arcsin (d*x) ≤ 8*Real.arcsin (p*x) := by
  obtain ⟨hc,hpc⟩ := cap_mem (k := 2/5) (by norm_num) (by norm_num)
  have hd : d∈Ico (0:ℝ) 1 := ⟨d_box.1,by linarith [d_box.2]⟩
  have hdp : d≤p := by linarith [d_box.2,p_bounds.1]
  have H := env_turn (L := 0) p_mem hc hd hdp hpc one_site_curvature.le
    (by simp [envelope,arcsin_p,arcsin_comp_c (2/5) (by norm_num),arcsin_d]; ring)
    (r := 0) le_rfl hx₀ hx₁ (by simp [envelope]) (by simp [envD,rad]; linarith [one_site_initial])
  simp only [envelope,zero_mul,sub_zero] at H
  linarith

#print axioms cap29
#print axioms cap40
#print axioms cap45
#print axioms one_site40
end Alexander

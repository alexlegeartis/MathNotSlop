import Green
import Mathlib.Topology.Order.IntermediateValue
open Set Metric Real
noncomputable section
namespace NP
def ray : V := xyz (4/5) 0 (3/5)
theorem norm_ray : ‖ray‖ = 1 := by rw [ray,norm_xyz]; norm_num
theorem norm_ray_smul (s : ℝ) (hs : 0 ≤ s) : ‖s • ray‖ = s := by
  rw [norm_smul,norm_ray,Real.norm_eq_abs,abs_of_nonneg hs,mul_one]
theorem H_ray (s : ℝ) : H (s • ray) = -(9/25) * s^3 -(3/5)*s := by
  norm_num [H,ray]
  ring
theorem H_ray_neg (s : ℝ) (hs : 0 < s) : H (s • ray) < 0 := by
  rw [H_ray]
  have h : 0 < s^3 := pow_pos hs _
  linarith
theorem energy_ray_inner {t : ℝ} (ht : 0 < t) (ht' : t < 1/100) :
    energy t ray < 1 := by
  have hn := H_ray_neg 1 zero_lt_one
  rw [one_smul] at hn
  have hup : u t ray < 1 := by unfold u; linarith [mul_neg_of_pos_of_neg ht hn]
  have hlo : 1/2 < u t ray := u_pos ht ht' (by simp [norm_ray])
  unfold energy qnorm
  rw [norm_ray,one_pow,one_mul]
  nlinarith

theorem asymmetry {t : ℝ} (ht : 0 < t) (ht' : t < 1/100)
    (hfront : frontier (domain t) = {x | x ∈ ball (0:V) 2 ∧ energy t x = 1}) :
    reflect '' frontier (domain t) ≠ frontier (domain t) := by
  let g : ℝ → ℝ := fun s => energy t (s • ray)
  have hc : Continuous g := (energy_smooth t).continuous.comp (by fun_prop)
  have h1 : g 1 < 1 := by simpa [g] using energy_ray_inner ht ht'
  have h2 : 1 < g 2 := energy_outer ht ht' _ (by
    simp [dist_zero_right,norm_ray_smul (2:ℝ) (by norm_num)])
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    hc.continuousOn (show (1:ℝ) ∈ Icc (g 1) (g 2) from ⟨h1.le,h2.le⟩)
  have hspos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
  have hslt : s < 2 := by
    rcases lt_or_eq_of_le hs.2 with h|h
    · exact h
    · subst s; linarith
  let x := s • ray
  have hnorm : ‖x‖ = s := norm_ray_smul s hspos.le
  have hex : energy t x = 1 := he
  have hmem : x ∈ frontier (domain t) := by
    rw [hfront]; exact ⟨by simpa [dist_zero_right,hnorm] using hslt,hex⟩
  have hH : H x < 0 := H_ray_neg s hspos
  have hU : u t x < u t (reflect x) := by
    unfold u
    rw [H_reflect]
    nlinarith [mul_neg_of_pos_of_neg ht hH]
  have hUpos : 0 < u t x := by linarith [u_pos ht ht' (show ‖x‖ ≤ 2 by rw [hnorm]; exact hs.2)]
  have hsq : (u t x)^2 < (u t (reflect x))^2 := by
    nlinarith
  have hnormpos : 0 < qnorm x := by unfold qnorm; rw [hnorm]; positivity
  have href : 1 < energy t (reflect x) := by
    rw [← hex]
    unfold energy qnorm at *
    rw [norm_reflect]
    exact mul_lt_mul_of_pos_left hsq hnormpos
  intro hc'
  have hRmem : reflect x ∈ frontier (domain t) := by
    rw [← hc']; exact ⟨x,hmem,rfl⟩
  rw [hfront] at hRmem
  linarith [hRmem.2]

/-- Witness has smooth positive density on a neighborhood of each surface
    point, not just continuity as in the original problem. -/
theorem problem150_smooth (lg : RegularLevelGeometry) (st : Stability)
    (gp : GreenRepresentation) :
    ∃ K : Set V, GoodBody K ∧ ∃ f : V → ℝ,
      (∀ x ∈ frontier K, ContDiffAt ℝ (⊤ : ℕ∞) f x ∧ 0 < f x) ∧
      (∀ y : V, 2 < ‖y‖ → potential K f y = ‖y‖⁻¹) ∧
      reflect '' frontier K ≠ frontier K ∧
      north ∈ frontier K ∧ south ∈ frontier K ∧ f south < f north := by
  obtain ⟨ε,hε,he⟩ := stable_energy st
  let t := min ε (1/100) / 2
  have hm : 0 < min ε (1/100) := lt_min hε (by norm_num)
  have ht : 0 < t := half_pos hm
  have htε : |t| < ε := by
    rw [abs_of_pos ht]; exact lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)
  have ht' : t < 1/100 := lt_of_lt_of_le (half_lt_self hm) (min_le_right _ _)
  obtain ⟨hK,hint,hfront⟩ := lg 2 1 (energy t) (by norm_num) (by norm_num)
    (energy_smooth t) (he t htε) (energy_outer ht ht')
    ⟨0,by simp,by simp⟩
  change GoodBody (domain t) at hK
  change interior (domain t) = _ at hint
  change frontier (domain t) = _ at hfront
  have h0 : (0:V) ∈ interior (domain t) := by rw [hint]; simp
  have hbd (x : V) (hx : x ∈ frontier (domain t)) : u t x = ‖x‖⁻¹ := by
    rw [hfront] at hx
    apply corrector_on_level ht ht' (by simpa [dist_zero_right] using hx.1) hx.2
  obtain ⟨hd,hext⟩ := gp (domain t) (u t) hK h0 (u_smooth t) (lap_u t) hbd
  refine ⟨domain t,hK,density (u t),hd,?_,asymmetry ht ht' hfront,?_,?_,?_⟩
  · intro y hy
    apply hext
    intro hy'
    have hh : ‖y‖ ≤ 2 := by simpa [domain,levelSet,dist_zero_right] using hy'.1
    exact (not_le_of_gt hy) hh
  · rw [hfront]; simp [dist_zero_right]
  · rw [hfront]; simp [dist_zero_right]
  · obtain ⟨hn,hs⟩ := density_poles ht ht'
    rw [hn,hs]
    exact (div_lt_div_iff_of_pos_right (by positivity : 0 < 4*Real.pi)).2 (by linarith)
theorem problem150 (lg : RegularLevelGeometry) (st : Stability)
    (gp : GreenRepresentation) : Q150 := by
  obtain ⟨K,hK,f,hf,hext,hasym,hn,hs,hlt⟩ := problem150_smooth lg st gp
  refine ⟨K,hK,f,?_,fun x hx => (hf x hx).2,⟨2,by norm_num,?_⟩,hasym,⟨north,hn,?_,?_,?_⟩⟩
  · exact fun x hx => (hf x hx).1.continuousAt.continuousWithinAt
  · intro y hy
    rw [hext y hy,hext (reflect y) (by simpa using hy),norm_reflect]
  · simpa using hs
  · simpa using north_ne_south.symm
  · simpa using ne_of_lt hlt
end NP

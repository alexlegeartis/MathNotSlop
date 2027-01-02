import Scalar
noncomputable section
open Finset Set Filter Topology
open scoped BigOperators Classical
namespace DS
def pol (q : ℝ) : ℝ := 3*q^8-4*q^7+1
def starVal (q : ℝ) : ℝ := 3*q+q^(-7:ℤ)
def invSum (q : ℝ) : ℝ :=
  q⁻¹ + q⁻¹^2 + q⁻¹^3 + q⁻¹^4 + q⁻¹^5 + q⁻¹^6 + q⁻¹^7
theorem factor_star {q : ℝ} (hq : 0<q) :
    starVal q-4=(q-1)*(3-invSum q) := by
  unfold starVal invSum
  rw [show (-7:ℤ) = -((7:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast]
  field_simp [hq.ne'] <;> ring
theorem factor_pol {q : ℝ} (hq : 0<q) :
    pol q=q^7*(starVal q-4) := by
  unfold pol starVal
  rw [show (-7:ℤ) = -((7:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast]
  field_simp [hq.ne'] <;> ring

theorem invSum_strict {p q : ℝ} (hp : 0<p) (h : p<q) : invSum q < invSum p := by
  have hlt : q⁻¹ < p⁻¹ := (inv_lt_inv₀ (hp.trans h) hp).2 h
  have hpos : 0≤q⁻¹ := inv_nonneg.mpr (hp.trans h).le
  have hp2 := pow_le_pow_left₀ hpos hlt.le 2
  have hp3 := pow_le_pow_left₀ hpos hlt.le 3
  have hp4 := pow_le_pow_left₀ hpos hlt.le 4
  have hp5 := pow_le_pow_left₀ hpos hlt.le 5
  have hp6 := pow_le_pow_left₀ hpos hlt.le 6
  have hp7 := pow_le_pow_left₀ hpos hlt.le 7
  unfold invSum
  linarith
theorem star_root_iff {q : ℝ} (hq : 1<q) : pol q=0 ↔ starVal q=4 := by
  rw [factor_pol (by linarith : 0<q),mul_eq_zero]
  have hne : q^7≠0 := pow_ne_zero _ (by linarith)
  simp [hne,sub_eq_zero]
theorem star_root_sum {q : ℝ} (hq : 1<q) (h : pol q=0) : invSum q=3 := by
  have he := (star_root_iff hq).mp h
  have H := factor_star (show 0<q by linarith)
  rw [he,sub_self] at H
  have he' := (mul_eq_zero.mp H.symm).resolve_left (sub_ne_zero.mpr hq.ne')
  linarith

theorem root_exists : ∃ q : ℝ,p1<q ∧ pol q=0 := by
  have hp : p1<2 := by norm_num [p1]
  have hcont : Continuous pol := by unfold pol; fun_prop
  have h1 : pol p1<0 := by norm_num [p1,pol]
  have h2 : 0<pol 2 := by norm_num [pol]
  obtain ⟨q,hq,hval⟩ := intermediate_value_Icc hp.le hcont.continuousOn (show (0:ℝ)∈Set.Icc (pol p1) (pol 2) from ⟨h1.le,h2.le⟩)
  have hlt : p1<q := lt_of_le_of_ne hq.1 (by intro h; rw [h,hval] at h1; exact lt_irrefl _ h1)
  exact ⟨q,hlt,hval⟩

theorem root_unique {q w : ℝ} (hq : 1<q) (hw : 1<w) (h : pol q=0) (h' : pol w=0) : q=w := by
  have h1 := star_root_sum hq h
  have h2 := star_root_sum hw h'
  rcases lt_trichotomy q w with he|he|he
  · have H := invSum_strict (by linarith : 0<q) he
    linarith
  · exact he
  · have H := invSum_strict (by linarith : 0<w) he
    linarith

theorem star_base_iff {q0 q : ℝ} (hq0 : 1<q0) (hroot : pol q0=0) (hq : 1<q) :
    4≤starVal q ↔ q0≤q := by
  have h0 := star_root_sum hq0 hroot
  have H := factor_star (by linarith : 0<q)
  constructor
  · intro h
    by_contra! hlt
    have hh := invSum_strict (by linarith : 0<q) hlt
    have hneg : (q-1)*(3-invSum q)<0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  · intro h
    rcases h.lt_or_eq with he|he
    · have hh := invSum_strict (by linarith : 0<q0) he
      have hpos : 0<(q-1)*(3-invSum q) := mul_pos (by linarith) (by linarith)
      linarith
    · rw [←he,(star_root_iff hq0).mp hroot]

-- Exact rational arithmetic on only five values, not a poset enumeration.
theorem two_small_scalar {r : ℕ} (hr : 1≤r) (hr' : r≤5) :
    (r:ℝ)+2< p0^((r:ℤ)+1)+p0^((r:ℤ)-1)+p0^((r:ℤ)-3) := by
  interval_cases r <;> norm_num [p0]
theorem two_full_scalar_one : (3:ℝ)<2*p0+(p0)^(-3:ℤ) := by norm_num [p0]
theorem two_full_scalar {r : ℕ} (hr : 2≤r) (hr' : r≤5) :
    (r:ℝ)+2<2*p0^r+p0^((r:ℤ)-4)+p0^((r:ℤ)-6) := by
  interval_cases r <;> norm_num [p0]
theorem three_small_scalar {r : ℕ} (hr : 1≤r) (hr' : r≤2) :
    (r:ℝ)+3<2*p0^r+p0^(r+1) := by
  interval_cases r <;> norm_num [p0]
theorem three_full_scalar : (5:ℝ)<3*p0^2+p0^(-6:ℤ)+p0^(-8:ℤ) := by norm_num [p0]
end DS

import BarrierActualMertens
import BarrierVacancyMass
import BarrierActualGrid
open Filter Topology
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def primeWindow (ε C : ℝ) (x : ℕ) :=
  Nat.primesLE (upperIndex C (scaleL x)) \ Nat.primesLE (lowerIndex ε (scaleL x))

theorem lower_le_upper_eventually {ε C : ℝ} (hε : 0<ε) (hC : 0<C) :
    ∀ᶠ x : ℕ in atTop, lowerIndex ε (scaleL x) ≤ upperIndex C (scaleL x) := by
  have H := (tendsto_order.1 ((lowerIndex_double_log_ratio hε).comp scaleL_atTop)).2
    (1/2) (by norm_num)
  have J := (tendsto_order.1 ((upperIndex_double_log_ratio hC).comp scaleL_atTop)).1
    (1/2) (by norm_num)
  filter_upwards [H,J,scaleL_atTop.eventually_gt_atTop 0,
    ((upperIndex_atTop hC).comp scaleL_atTop).eventually_gt_atTop 1] with x hx hxx hL hi
  by_contra! h
  have hg1 : (1:ℝ)<(upperIndex C (scaleL x):ℝ) := by exact_mod_cast hi
  have hg2 : (upperIndex C (scaleL x):ℝ) ≤ lowerIndex ε (scaleL x) := by exact_mod_cast h.le
  have hl := Real.log_le_log (zero_lt_one.trans hg1) hg2
  have hh := Real.log_le_log (Real.log_pos hg1) hl
  have hd := div_le_div_of_nonneg_right hh hL.le
  change scaleL (upperIndex C _) / scaleL x ≤ scaleL (lowerIndex ε _) / scaleL x at hd
  exact (not_lt_of_ge hd) (hx.trans hxx)

theorem primeWindow_mem_lower {ε C : ℝ} {x p : ℕ} (h : p∈primeWindow ε C x) :
    lowerIndex ε (scaleL x)<p := by
  have H := Finset.mem_sdiff.mp h
  rw [Nat.mem_primesLE] at H
  exact lt_of_not_ge (fun hp => H.2 (Nat.mem_primesLE.mpr ⟨hp,H.1.2⟩))

theorem window_harmonic_rate {ε C : ℝ} (hε : 0<ε) (hC : 0<C) (hm : PrimeHarmonicMertens) :
    Tendsto (fun x : ℕ => (∑ p ∈ primeWindow ε C x, (1:ℝ)/(p:ℝ))/scaleL x)
      atTop (𝓝 1) := by
  refine (actual_prime_harmonic_mertens hε hC hm).congr' ?_
  filter_upwards [lower_le_upper_eventually hε hC] with x hx
  have H : Nat.primesLE (lowerIndex ε (scaleL x)) ⊆ Nat.primesLE (upperIndex C (scaleL x)) := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hx,hp.2⟩
  rw [primeWindow, Finset.sum_sdiff_eq_sub H]
  rfl

theorem window_numberLabels_eventually (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ x : ℕ in atTop, 2≤numberLabels ε (scaleL x) :=
  (tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop hε scaleL_atTop)).eventually_ge_atTop 2

theorem window_shifted_difference (ε C : ℝ) (hε : 0<ε) :
    ∀ᶠ x : ℕ in atTop,
      let m := numberLabels ε (scaleL x)
      let P := primeWindow ε C x
      0 ≤ (∑ p ∈ P, (1:ℝ)/((p:ℝ)-m))-(∑ p ∈ P, (1:ℝ)/p) ∧
      (∑ p ∈ P, (1:ℝ)/((p:ℝ)-m))-(∑ p ∈ P, (1:ℝ)/p) ≤ 1 := by
  filter_upwards [window_numberLabels_eventually ε hε] with x hx
  dsimp only
  let m := numberLabels ε (scaleL x)
  let P := primeWindow ε C x
  have hm : 2≤m := hx
  have Hm : 2*m≤m^4 := by
    calc
      _ ≤ m*m := Nat.mul_le_mul_right m hm
      _ = m^2 := by ring
      _ ≤ m^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have Ha : 0<m^4 := by positivity
  have Hp (p:ℕ) (h:p∈P) : m^4<p := primeWindow_mem_lower h
  rw [← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg ?_,(prime_mass_defect P Ha Hm Hp).trans ?_⟩
  · intro p hp
    have H := Hp p hp
    have hh : (m:ℝ)<p := by exact_mod_cast (show m<p by omega)
    have hm0 : (0:ℝ)≤m := Nat.cast_nonneg _
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr hh) (by linarith)
  · push_cast
    apply (div_le_iff₀ (by positivity : 0<(m:ℝ)^4)).mpr
    have ht : (2:ℝ)≤m := by exact_mod_cast hm
    nlinarith [sq_nonneg ((m:ℝ)^2-4),sq_nonneg ((m:ℝ)-2)]

theorem window_shifted_rate {ε C : ℝ} (hε : 0<ε) (hC : 0<C) (hm : PrimeHarmonicMertens) :
    Tendsto (fun x : ℕ => (∑ p ∈ primeWindow ε C x,
      (1:ℝ)/((p:ℝ)-numberLabels ε (scaleL x)))/scaleL x) atTop (𝓝 1) := by
  have H := window_harmonic_rate hε hC hm
  let e (x : ℕ) := (∑ p ∈ primeWindow ε C x,
    (1:ℝ)/((p:ℝ)-numberLabels ε (scaleL x)))-(∑ p ∈ primeWindow ε C x, (1:ℝ)/p)
  have he : Tendsto (fun x => e x/scaleL x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [one_div] using scaleL_atTop.inv_tendsto_atTop) ?_ ?_
    · filter_upwards [window_shifted_difference ε C hε,scaleL_atTop.eventually_gt_atTop 0] with x hx hL
      exact div_nonneg hx.1 hL.le
    · filter_upwards [window_shifted_difference ε C hε,scaleL_atTop.eventually_gt_atTop 0] with x hx hL
      have hh : e x ≤ 1 := hx.2
      change e x/scaleL x ≤ (scaleL x)⁻¹
      rw [← one_div]
      exact div_le_div_of_nonneg_right hh hL.le
  have J := H.add he
  rw [add_zero] at J
  exact J.congr (by intro x; unfold e; ring)

#print axioms window_shifted_rate
end OSP.Erdos413

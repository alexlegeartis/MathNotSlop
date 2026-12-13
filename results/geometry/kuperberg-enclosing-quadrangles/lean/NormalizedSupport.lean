import PaidSupport

namespace OSP.Kuperberg
open MeasureTheory Set

theorem normalized_right_support {K : Set XY} {l r b t T X Y s : ℝ}
    (hcv : Convex ℝ K) (hr : 1 < r) (hl : 1 ≤ l)
    (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hTₗ : -1 ≤ T) (hTᵤ : T ≤ 1) (hX : X ≤ r)
    (hYₗ : -b ≤ Y) (hYᵤ : Y ≤ t)
    (hA : ((1,-1):XY) ∈ K) (hB : ((1,1):XY) ∈ K)
    (hTip : ((r,T):XY) ∈ K) (hp : ((X,Y):XY) ∈ K)
    (hfinite : volume (K ∩ {p : XY | 1 ≤ p.1}) ≠ ⊤)
    (hbase : r-1 ≤ (volume (K ∩ {p : XY | 1 ≤ p.1})).toReal)
    (hs : |s| * max ((T+b)/(b+t)) (1-(T+b)/(b+t)) ≤ (r-1)/(l+r)) :
    (X+l)/(l+r) + s*((Y+b)/(b+t)) ≤
      1 + s*((T+b)/(b+t)) + 2*((volume (K ∩ {p : XY | 1 ≤ p.1})).toReal-(r-1))/(l+r) := by
  let e := (volume (K ∩ {p : XY | 1 ≤ p.1})).toReal-(r-1)
  have he : 0 ≤ e := sub_nonneg.mpr hbase
  have hx : 0 < l+r := by linarith
  have hy : 0 < b+t := by linarith
  have hα₀ : 0 ≤ (T+b)/(b+t) := div_nonneg (by linarith) hy.le
  have hα₁ : (T+b)/(b+t) ≤ 1 := (div_le_iff₀ hy).mpr (by linarith)
  change _ ≤ 1+s*((T+b)/(b+t))+2*e/(l+r)
  by_cases hh : X ≤ 1
  · have hu : (X+l)/(l+r) ≤ 1-(r-1)/(l+r) := by
      calc
        _ ≤ ((l+r)-(r-1))/(l+r) := div_le_div_of_nonneg_right (by linarith) hx.le
        _ = _ := by field_simp [hx.ne'] <;> ring
    have hv₀ : 0 ≤ (Y+b)/(b+t) := div_nonneg (by linarith) hy.le
    have hv₁ : (Y+b)/(b+t) ≤ 1 := (div_le_iff₀ hy).mpr (by linarith)
    have hshadow := shadow_beyond_box hu hv₀ hv₁ hα₀ hα₁ hs
    linarith [div_nonneg (show 0 ≤ 2*e by linarith) hx.le]
  · have hcv' : Convex ℝ (K ∩ {p : XY | 1 ≤ p.1}) := by
      apply hcv.inter
      apply convex_halfSpace_ge (show IsLinearMap ℝ (fun p : XY => p.1) from ⟨by intros; rfl, by intros; rfl⟩)
    have hm (u : ℝ) (h0 : 0 ≤ u) (hle : u/(b+t) ≤ max ((T+b)/(b+t)) (1-(T+b)/(b+t))) :
        |(s*(l+r)/(b+t))*u| ≤ r-1 := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hx, abs_of_pos hy, abs_of_nonneg h0]
      have h' := (mul_le_mul_of_nonneg_left hle (abs_nonneg s)).trans hs
      have h'' := (le_div_iff₀ hx).mp h'
      calc
        |s| * (l+r) / (b+t) * u = (|s| * (u/(b+t))) * (l+r) := by ring
        _ ≤ r-1 := h''
    have h₁ : (1-T)/(b+t) ≤ 1-(T+b)/(b+t) := by
      calc
        _ ≤ ((b+t)-(T+b))/(b+t) := div_le_div_of_nonneg_right (by linarith) hy.le
        _ = _ := by field_simp [hy.ne'] <;> ring
    have h₂ : (1+T)/(b+t) ≤ (T+b)/(b+t) := div_le_div_of_nonneg_right (by linarith) hy.le
    have hpay := paid_inside_support hcv' hfinite
      ⟨hA, by norm_num⟩ ⟨hB, by norm_num⟩ ⟨hTip,hr.le⟩
      ⟨hp,(le_of_lt (lt_of_not_ge hh))⟩ hr hX hbase
      (hm (1-T) (by linarith) (h₁.trans (le_max_right _ _)))
      (hm (1+T) (by linarith) (h₂.trans (le_max_left _ _)))
    change X+s*(l+r)/(b+t)*Y ≤ r+s*(l+r)/(b+t)*T+2*e at hpay
    have hp' : X+l+s*((Y+b)/(b+t))*(l+r) ≤
        (l+r)+s*((T+b)/(b+t))*(l+r)+2*e := by
      calc
        _ = X+s*(l+r)/(b+t)*Y + (l+s*(l+r)/(b+t)*b) := by ring
        _ ≤ (r+s*(l+r)/(b+t)*T+2*e) + (l+s*(l+r)/(b+t)*b) :=
          add_le_add hpay (le_refl _)
        _ = _ := by ring
    calc
      _ = (X+l+s*((Y+b)/(b+t))*(l+r))/(l+r) := by
        field_simp [hx.ne'] <;> ring
      _ ≤ ((l+r)+s*((T+b)/(b+t))*(l+r)+2*e)/(l+r) :=
        div_le_div_of_nonneg_right hp' hx.le
      _ = _ := by field_simp [hx.ne'] <;> ring
#print axioms normalized_right_support
end OSP.Kuperberg

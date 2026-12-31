import Geometry
open Set MeasureTheory
namespace PrescribedRectangle
def topCap (K : Set Plane) (t : ℝ) := {p ∈ K | t ≤ p.2}

lemma capSide {a b x y X Y w h : ℝ} (hw : 0<w) (hh : 0<h)
    (hn : a ≠ 0 ∨ b ≠ 0) (hr : 0 ≤ a*w) (hd : 0 ≤ b*(-h))
    (ht : 0 < Y) (hp : 0 ≤ a*X+b*Y) (hy : 0 ≤ y)
    (hx : 0 ≤ a*x+b*y) : 0 ≤ x := by
  have ha : 0 ≤ a := by nlinarith
  have hb : b ≤ 0 := by nlinarith
  have hpos : 0 < a := by
    rcases ha.eq_or_lt with he|he
    · have hbn : b ≠ 0 := hn.resolve_left (not_not.mpr he.symm)
      rw [← he, zero_mul, zero_add] at hp
      exact False.elim ((not_lt_of_ge hp) (mul_neg_of_neg_of_pos (lt_of_le_of_ne hb hbn) ht))
    · exact he
  by_contra! hneg
  exact (not_lt_of_ge hx) (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hpos hneg)
    (mul_nonpos_of_nonpos_of_nonneg hb hy))

lemma normalizedFold {K : Set Plane} (hc : Convex ℝ K) (hk : IsCompact K)
    {w h T : ℝ} (hw : 0<w) (hh : 0<h) (wh : w*h=4/9)
    (base : ∀ x ∈ Icc 0 w, (x,-h) ∈ K)
    (strip : ∀ p ∈ topCap K 0, p.1 ∈ Icc 0 w)
    (height : ∀ p ∈ K, p.2 ≤ T)
    (big : 2/9 ≤ area (topCap K 0))
    (tri : h<T → w*T/2 ≤ area (topCap K 0)) :
    ∃ t : ℝ, 2/9 ≤ area (topCap K t) ∧
      ∀ p ∈ topCap K t, (p.1,2*t-p.2) ∈ K := by
  let t := max 0 ((T-h)/2)
  have ht : 0 ≤ t := le_max_left _ _
  refine ⟨t, ?_, ?_⟩
  · by_cases hT : T ≤ h
    · simpa [t, max_eq_left (show (T-h)/2 ≤ 0 by linarith)] using big
    let B : Set Plane := Icc 0 w ×ˢ Icc 0 t
    have cb : IsCompact B := isCompact_Icc.prod isCompact_Icc
    have ct : IsCompact (topCap K t) := hk.inter_right (isClosed_le continuous_const continuous_snd)
    have sub : topCap K 0 ⊆ topCap K t ∪ B := by
      intro p hp
      rcases le_total t p.2 with he|he
      · exact Or.inl ⟨hp.1,he⟩
      · exact Or.inr ⟨strip p hp,hp.2,he⟩
    have box : area B = w*t := by
      change ((volume : Measure ℝ).prod volume).real (Icc 0 w ×ˢ Icc 0 t) = _
      rw [measureReal_prod_prod, Real.volume_real_Icc_of_le hw.le,
        Real.volume_real_Icc_of_le ht, sub_zero, sub_zero]
    have hm : area (topCap K 0) ≤ area (topCap K t) + area B :=
      (measureReal_mono sub (ct.union cb).measure_lt_top.ne).trans (measureReal_union_le _ _)
    have et : t=(T-h)/2 := max_eq_right (by linarith)
    rw [box] at hm
    have he : w*t=w*((T-h)/2) := by rw [et]
    rw [he] at hm
    nlinarith [tri (lt_of_not_ge hT)]
  · rintro ⟨x,y⟩ ⟨hp,hy⟩
    change t ≤ y at hy
    have yl : 0 ≤ y := ht.trans hy
    have yt : y ≤ T := height _ hp
    have ht' : (T-h)/2 ≤ t := le_max_right _ _
    have hb := base x (strip (x,y) ⟨hp,yl⟩)
    let r := (2*t-y+h)/(y+h)
    have dp : 0 < y+h := by linarith
    have hr : 0 ≤ r := div_nonneg (by linarith) dp.le
    have hr' : r ≤ 1 := (div_le_one dp).mpr (by linarith)
    have mem := hc hb hp (sub_nonneg.mpr hr') hr (sub_add_cancel 1 r)
    have he : (1-r) • ((x,-h) : Plane) + r • ((x,y) : Plane) = (x,2*t-y) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · ring
      · unfold r; field_simp; ring
    rw [he] at mem
    exact mem
end PrescribedRectangle

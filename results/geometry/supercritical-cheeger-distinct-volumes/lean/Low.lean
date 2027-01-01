import Representative
open Set Filter Topology MeasureTheory
namespace CS
noncomputable section

def kappa : ℝ := 1/a
lemma kappa_eq : kappa=4 := by norm_num [kappa,a]
lemma ordinary_h_le_two (prior : DiskInput) {E : Set Point} (h : Cheeger Ω 1 E) : ratio 1 E≤2 :=
  (h.2 _ (unit_adm prior)).trans_eq (unit_ratio prior)

lemma ordinary_h_ge_one (prior : IsoInput) {E : Set Point} (h : Cheeger Ω 1 E) : 1≤ratio 1 E := by
  let v := area E
  have hv : 0<v := area_pos h.1
  have hv9 : v≤9 := area_le_M h.1
  have hs : Real.sqrt v≤3 := by
    have H := Real.sq_sqrt hv.le
    nlinarith [Real.sqrt_nonneg v]
  have hpi : 3/2≤Real.sqrt Real.pi := by
    have H := Real.sq_sqrt Real.pi_pos.le
    nlinarith [Real.sqrt_nonneg Real.pi,Real.pi_gt_three]
  have H := prior E h.1.2.1 (finite_subΩ h.1.1) h.1.2.2.2
  change 2*Real.sqrt Real.pi*Real.sqrt v≤perimeter E at H
  have hV : v≤perimeter E := by
    have H1 := mul_le_mul_of_nonneg_right hpi (Real.sqrt_nonneg v)
    have H2 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg v)
    nlinarith [Real.sq_sqrt hv.le]
  rw [ratio_one]
  exact (le_div_iff₀ hv).mpr (by simpa using hV)
lemma inv_R_le_one : 1/R Ω≤1 := (div_le_one (by linarith [R_bounds.1])).mpr R_bounds.1

/-- VI-2332 draft: compare actual minimizers of two different linear penalties. -/
theorem order_min {U E F : Set Point} {h k : ℝ} (hk : h < k)
    (he : MinF U h E) (hf : MinF U k F) : area E ≤ area F := by
  have A := he.2 F hf.1
  have B := hf.2 E he.1
  unfold energy at A B
  by_contra! hgt
  nlinarith [mul_pos (sub_pos.mpr hk) (sub_pos.mpr hgt)]
theorem tie_min {U E F : Set Point} {h k : ℝ}
    (he : MinF U h E) (hf : MinF U k F) (tie : area E = area F) :
    MinF U k E := by
  refine ⟨he.1, fun G hG => le_trans ?_ (hf.2 G hG)⟩
  have A := he.2 F hf.1
  unfold energy at A ⊢
  rw [tie] at A ⊢
  linarith

lemma endpoints_min (priorJ : PolygonJordanInput) (priorD : DiskInput)
    (priorL : LSExtremesInput) :
    MinF Ω kappa E0 ∧ MinF Ω kappa E1 := by
  exact priorL Ω (Ω_jordan priorJ) frontier_measure_zero no_necks a apos radius_gt_a core_interior_nonempty
    ⟨ball 1 (-1,0),unit_adm priorD,by rw [unit_ratio priorD,←kappa,kappa_eq]; norm_num⟩

/-- Strict low-side exclusion, using the earlier uniqueness of prescribed curvature
    rather than differentiability of the isoperimetric profile. -/
theorem low_volume (priorJ : PolygonJordanInput) (priorD : DiskInput) (priorI : IsoInput)
    (priorU : LSUniquenessInput) (h0 : MinF Ω kappa E0)
    {H : Set Point} (hH : Cheeger Ω 1 H) : area H<V0 := by
  let h := ratio 1 H
  have hle : h≤2 := ordinary_h_le_two priorD hH
  have hge : 1≤h := ordinary_h_ge_one priorI hH
  have hhk : h<kappa := by rw [kappa_eq]; linarith
  have hHmin : MinF Ω h H := ordinary_minF hH
  have hm := order_min hhk hHmin h0
  have hn : area H≠V0 := by
    intro ht
    have ht' : area H=area E0 := ht
    have htie := tie_min hHmin h0 ht'
    have hR : 1/R Ω≤h := inv_R_le_one.trans hge
    have hkR : 1/R Ω≤kappa := hR.trans hhk.le
    have he := priorU Ω (Ω_jordan priorJ) frontier_measure_zero no_necks H hH h kappa
      hR hkR le_rfl hhk.le H H hHmin htie rfl
      (by rw [ht]; exact V0_above_inball.le)
      (by rw [ht]; exact V0_lt_V1.trans V1_lt_M)
    exact hhk.ne he
  exact lt_of_le_of_ne hm hn

end
end CS

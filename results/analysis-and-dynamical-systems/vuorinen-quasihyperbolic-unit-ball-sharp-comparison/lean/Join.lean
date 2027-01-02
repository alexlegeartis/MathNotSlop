import Core
open Set MeasureTheory
open scoped Interval
namespace QHyp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {δ : E → ℝ} {x y z : E} (p : Path δ x y) (q : Path δ y z)
noncomputable def joined (s : ℝ) := if s ≤ p.T then p.γ s else q.γ (s-p.T)
lemma joined_left {s : ℝ} (h : s ≤ p.T) : joined p q s = p.γ s := if_pos h
lemma joined_right {s : ℝ} (h : p.T ≤ s) : joined p q s = q.γ (s-p.T) := by
  rcases h.eq_or_lt with e|l
  · subst s; rw [joined_left p q le_rfl,sub_self,q.start,p.finish]
  · exact if_neg (not_le.mpr l)
lemma join_dist {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ p.T+q.T) (hst : s ≤ t) :
    dist (joined p q s) (joined p q t) ≤ t-s := by
  by_cases h : t ≤ p.T
  · rw [joined_left p q (hst.trans h),joined_left p q h]
    simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst),neg_sub] using
      p.lip.dist_le_mul s ⟨hs,hst.trans h⟩ t ⟨hs.trans hst,h⟩
  rw [joined_right p q (le_of_not_ge h)]
  have ht' : t-p.T ∈ Icc 0 q.T := ⟨by linarith,by linarith⟩
  by_cases l : s ≤ p.T
  · rw [joined_left p q l]
    have A : dist (p.γ s) y ≤ p.T-s := by
      simpa [p.finish,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr l),neg_sub] using
        p.lip.dist_le_mul s ⟨hs,l⟩ p.T ⟨p.hT,le_rfl⟩
    have B : dist y (q.γ (t-p.T)) ≤ t-p.T := by
      simpa [q.start,Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)),neg_sub] using
        q.lip.dist_le_mul 0 ⟨le_rfl,q.hT⟩ (t-p.T) ht'
    exact (dist_triangle _ y _).trans (by linarith)
  · rw [joined_right p q (le_of_not_ge l)]
    have C := q.lip.dist_le_mul (s-p.T) (show s-p.T ∈ Icc 0 q.T from ⟨by linarith,by linarith⟩) (t-p.T) ht'
    simpa [Real.dist_eq,sub_sub_sub_cancel_right,abs_of_nonpos (sub_nonpos.mpr hst),neg_sub] using C
noncomputable def joinPath : Path δ x z where
  T := p.T+q.T
  γ := joined p q
  hT := add_nonneg p.hT q.hT
  start := by rw [joined_left p q p.hT,p.start]
  finish := by rw [joined_right p q (le_add_of_nonneg_right q.hT),add_sub_cancel_left,q.finish]
  lip := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simp only [NNReal.coe_one,one_mul,Real.dist_eq]
    rcases le_total s t with l|l
    · rw [abs_of_nonpos (sub_nonpos.mpr l),neg_sub]; exact join_dist p q hs.1 ht.2 l
    · rw [dist_comm,abs_of_nonneg (sub_nonneg.mpr l)]; exact join_dist p q ht.1 hs.2 l
  inside := by
    rintro s ⟨hs,ht⟩
    rcases le_total s p.T with l|l
    · rw [joined_left p q l]; exact p.inside _ ⟨hs,l⟩
    · rw [joined_right p q l]; exact q.inside _ ⟨by linarith,by linarith⟩
theorem join_cost (hc : Continuous δ) : cost (joinPath p q) = cost p + cost q := by
  let f := fun s => (δ (joined p q s))⁻¹
  have H : IntervalIntegrable f volume 0 (p.T+q.T) := cost_integrable (joinPath p q) hc
  have L := p.hT
  have R : p.T ≤ p.T+q.T := le_add_of_nonneg_right q.hT
  have A : IntervalIntegrable f volume 0 p.T := H.mono_set (by
    rw [uIcc_of_le L,uIcc_of_le (L.trans R)]; exact Icc_subset_Icc le_rfl R)
  have B : IntervalIntegrable f volume p.T (p.T+q.T) := H.mono_set (by
    rw [uIcc_of_le R,uIcc_of_le (L.trans R)]; exact Icc_subset_Icc L le_rfl)
  change (∫ s in 0..p.T+q.T, f s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals A B]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le L]
    intro s hs
    simp [f,joined_left p q hs.2]
  · calc
      _ = ∫ s in p.T..p.T+q.T, (δ (q.γ (s-p.T)))⁻¹ := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le R]
        intro s hs
        simp [f,joined_right p q hs.1]
      _ = cost q := by
        simpa [cost] using intervalIntegral.integral_comp_sub_right
          (fun s => (δ (q.γ s))⁻¹) (a := p.T) (b := p.T+q.T) p.T
include p q in
theorem k_triangle (hc : Continuous δ) : k δ x z ≤ k δ x y + k δ y z := by
  apply sub_le_iff_le_add.mp
  apply le_k p
  intro u
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  apply le_k q
  intro v
  rw [sub_le_iff_le_add,add_comm,← join_cost u v hc]
  exact k_le _
end QHyp

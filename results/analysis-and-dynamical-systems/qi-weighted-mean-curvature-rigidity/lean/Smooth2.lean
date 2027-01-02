import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic
open Set Filter Topology
namespace QiScalar
lemma local_strict {a b : ℝ} {z : ℝ → ℝ} (hc : Continuous z)
    (h : ContDiffOn ℝ 2 z (Ioo a b)) (hn : ¬ ConcaveOn ℝ (Icc a b) z) :
    ∃ x ∈ Ioo a b, ∃ y ∈ Ioo a b, x < y ∧ StrictConvexOn ℝ (Icc x y) z ∧
      (MonotoneOn z (Icc x y) ∨ AntitoneOn z (Icc x y)) := by
  have h1 : ContDiffOn ℝ 1 (deriv z) (Ioo a b) :=
    h.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h2 : ContDiffOn ℝ 0 (deriv (deriv z)) (Ioo a b) :=
    h1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd := h.differentiableOn (by norm_num)
  have ex : ∃ t ∈ Ioo a b, 0 < deriv (deriv z) t := by
    by_contra! bad
    apply hn
    refine concaveOn_of_deriv2_nonpos (convex_Icc _ _) hc.continuousOn ?_ ?_ ?_
    · rw [interior_Icc]; exact hd
    · rw [interior_Icc]; exact h1.differentiableOn (by norm_num)
    · rw [interior_Icc]; exact bad
  obtain ⟨t,ht,ht2⟩ := ex
  have mem : Ioo a b ∩ {u | 0 < deriv (deriv z) u} ∈ 𝓝 t :=
    inter_mem (isOpen_Ioo.mem_nhds ht)
      ((h2.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht)).eventually (lt_mem_nhds ht2))
  obtain ⟨l,r,hlr,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp mem
  have mon : MonotoneOn (deriv z) (Ioo l r) := by
    apply StrictMonoOn.monotoneOn
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (h1.continuousOn.mono (sub.trans inter_subset_left)) ?_
    exact fun u hu => (sub (interior_subset hu)).2
  have cv (x y : ℝ) (xl : l < x) (yr : y < r) : StrictConvexOn ℝ (Icc x y) z := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc x y) hc.continuousOn ?_
    rw [interior_Icc]
    exact fun u hu => (sub (show u ∈ Ioo l r from ⟨xl.trans hu.1,hu.2.trans yr⟩)).2
  rcases le_total 0 (deriv z t) with hp|hp
  · obtain ⟨y,ty,yr⟩ := exists_between hlr.2
    have sy : Icc t y ⊆ Ioo l r := fun _ hu => ⟨hlr.1.trans_le hu.1,hu.2.trans_lt yr⟩
    refine ⟨t,ht,y,(sub ⟨hlr.1.trans ty,yr⟩).1,ty,cv _ _ hlr.1 yr,Or.inl ?_⟩
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
      (hd.mono (interior_subset.trans (sy.trans (sub.trans inter_subset_left)))) ?_
    exact fun u hu => hp.trans (mon hlr (sy (interior_subset hu)) (interior_subset hu).1)
  · obtain ⟨x,lx,xt⟩ := exists_between hlr.1
    have sx : Icc x t ⊆ Ioo l r := fun _ hu => ⟨lx.trans_le hu.1,hu.2.trans_lt hlr.2⟩
    refine ⟨x,(sub ⟨lx,xt.trans hlr.2⟩).1,t,ht,xt,cv _ _ lx hlr.2,Or.inr ?_⟩
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
      (hd.mono (interior_subset.trans (sx.trans (sub.trans inter_subset_left)))) ?_
    exact fun u hu => (mon (sx (interior_subset hu)) hlr (interior_subset hu).2).trans hp
end QiScalar

import Erosion
open Set Filter Topology MeasureTheory
namespace CS
noncomputable section

def ErosionTable (p : Point) : Prop :=
  (-2+a≤p.1 ∧ p.1≤ -a ∧ |p.2|≤2-a) ∨
  (-a<p.1 ∧ p.1<0 ∧ |p.2|≤a-Real.sqrt (a^2-p.1^2)) ∨
  (0≤p.1 ∧ p.1≤2-a ∧ p.2=0)

/-- Exact three cases of the published radius-a erosion table. -/
theorem erosion_table (p : Point) : p∈C a ↔ ErosionTable p := by
  constructor
  · intro hp
    obtain ⟨hl,hu,hb,ht,hs⟩ := (center_iff apos).mp hp
    have habs : |p.2|≤2-a := abs_le.mpr ⟨by linarith,ht⟩
    by_cases h : p.1≤ -a
    · exact Or.inl ⟨hl,h,habs⟩
    by_cases h0 : 0≤p.1
    · exact Or.inr (Or.inr ⟨h0,hu,arm_center_y_zero hp h0⟩)
    have hxa : -a<p.1 := lt_of_not_ge h
    have hx0 : p.1<0 := lt_of_not_ge h0
    have he : gx p= -p.1 := max_eq_right (by linarith)
    rw [he,neg_sq] at hs
    have hd : 0<a^2-p.1^2 := by
      have H := mul_pos (show 0<a+p.1 by linarith) (show 0<a-p.1 by linarith)
      nlinarith
    have hg : 0<a-|p.2| := by
      by_contra! h
      have hgy : gy p=0 := max_eq_left h
      rw [hgy] at hs
      nlinarith
    have hgy : gy p=a-|p.2| := max_eq_right hg.le
    rw [hgy] at hs
    have hS : Real.sqrt (a^2-p.1^2)≤a-|p.2| := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) hg.le).mp
      rw [Real.sq_sqrt hd.le]
      linarith
    exact Or.inr (Or.inl ⟨hxa,hx0,by linarith⟩)
  · rintro (h|h|h)
    · apply (center_iff apos).mpr
      obtain ⟨h1,h2,h3⟩ := h
      have h4 := abs_le.mp h3
      have gxH : a≤gx p := (show a≤ -p.1 by linarith).trans (le_max_right _ _)
      have HS := (sq_le_sq₀ apos.le (gx_nonneg p)).mpr gxH
      refine ⟨h1,by linarith,by linarith [h4.1],h4.2,?_⟩
      nlinarith [sq_nonneg (gy p)]
    · obtain ⟨h1,h2,h3⟩ := h
      apply (center_iff apos).mpr
      have hS := Real.sqrt_nonneg (a^2-p.1^2)
      have habs : |p.2|≤a := by linarith
      have h4 := abs_le.mp habs
      refine ⟨by linarith [show a=1/4 from rfl],by linarith [show a=1/4 from rfl],
        by linarith [h4.1,show a=1/4 from rfl],by linarith [h4.2,show a=1/4 from rfl],?_⟩
      have hd : 0<a^2-p.1^2 := by
        have H := mul_pos (show 0<a+p.1 by linarith) (show 0<a-p.1 by linarith)
        nlinarith
      have gxH : gx p= -p.1 := max_eq_right (by linarith)
      have gyH : gy p=a-|p.2| := max_eq_right (by linarith)
      have H := (sq_le_sq₀ hS (by linarith : 0≤a-|p.2|)).mpr (by linarith : Real.sqrt (a^2-p.1^2)≤a-|p.2|)
      rw [Real.sq_sqrt hd.le] at H
      rw [gxH,gyH,neg_sq]
      linarith
    · obtain ⟨h1,h2,h3⟩ := h
      have he : p=(p.1,0) := Prod.ext rfl h3
      rw [he]; exact arm_center h1 h2

lemma core_tendril_attach : Core∩Tendril=({(0,0)}:Set Point) := by
  ext p
  constructor
  · rintro ⟨h,h'⟩
    have hx : p.1≤0 := (core_subset h).2
    have hx' : 0≤p.1 := h'.1.1
    have hy : p.2=0 := h'.2
    exact Prod.ext (le_antisymm hx hx') hy
  · intro h
    have he : p=(0,0) := h
    subst p
    have h0 := arm_center (by norm_num : (0:ℝ)≤0) (by norm_num [a] : 0≤2-a)
    exact ⟨spec_subset_core ⟨h0,show ((0,0):Point).1≤0 from le_rfl⟩,by norm_num [Tendril,a]⟩
end
end CS

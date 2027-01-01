import ConvexBody
namespace Larman
noncomputable section
lemma a_scale (r : ℝ) (x : V) : a (r • x) = r^2*a x := by simp [a,smul_eq_mul]; ring
lemma b_scale (r : ℝ) (x : V) : b (r • x) = r^2*b x := by simp [b,smul_eq_mul]; ring
lemma F_scale (r : ℝ) (x : V) :
    F (r • x) = r^2*(a x+b x)+r^4*(a x)^2 := by rw [F,a_scale,b_scale]; ring
lemma outside_radial {x : V} (hx : F x=1) {r : ℝ} (hr : 1 < r) : 1 < F (r • x) := by
  have hn : x ≠ 0 := by intro h; rw [h,F_zero] at hx; norm_num at hx
  have hpos := dot_pos hn
  rw [dot_self] at hpos
  have hr2 : 1 < r^2 := by nlinarith
  have hr4 : 1 ≤ r^4 := by nlinarith [sq_nonneg (r^2-1)]
  have he := mul_pos (sub_pos.mpr hr2) hpos
  have he2 := mul_nonneg (sub_nonneg.mpr hr4) (sq_nonneg (a x))
  rw [F_scale]
  unfold F at hx
  nlinarith
lemma level_notInterior {x : V} (hx : F x=1) : x ∉ interior K := by
  intro hi
  let G : ℝ → V := fun t => t • x
  have hG : Continuous G := continuous_id.smul continuous_const
  have h1 : (1:ℝ) ∈ G ⁻¹' interior K := by simpa [G] using hi
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_interior.preimage hG).mem_nhds h1)
  let r := 1+e/2
  have hr : 1 < r := by dsimp [r]; linarith
  have hb : r ∈ Metric.ball (1:ℝ) e := by
    rw [Metric.mem_ball,Real.dist_eq]
    dsimp [r]
    have h' : (1+e/2:ℝ)-1=e/2 := by ring
    rw [h',abs_of_pos (by linarith : 0 < e/2)]
    linarith
  have hR : r • x ∈ K := interior_subset (hball hb)
  exact (not_le_of_gt (outside_radial hx hr)) hR
theorem frontier_level : frontier K = {x | F x=1} := by
  ext x
  rw [frontier,F_closed.closure_eq,Set.mem_diff]
  constructor
  · intro ⟨hx,hn⟩
    change F x=1
    have h : F x ≤ 1 := hx
    by_contra! hne
    exact hn (strict_mem (lt_of_le_of_ne h hne))
  · intro hx
    change F x=1 at hx
    exact ⟨hx.le,level_notInterior hx⟩

end
end Larman

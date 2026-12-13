import Depth

namespace OSP.Kuperberg

theorem depth_hypotheses_from_box {x y : ℝ} (hx : 0<x) (hy : 0<y)
    (hxy : 8≤x*y) (hm : x+y≤M) :
    let a := 1/2-1/x
    let b := 1/2-1/y
    h≤a ∧ h≤b ∧ S≤a+b ∧ P≤a*b := by
  dsimp only
  have hxL := width_lower hx hy hxy hm
  have hyL := width_lower hy hx (by rwa [mul_comm]) (by linarith)
  have hpL : 0<L := by norm_num [L]
  have hax : 1/x≤1/L := one_div_le_one_div_of_le hpL hxL.le
  have hay : 1/y≤1/L := one_div_le_one_div_of_le hpL hyL.le
  refine ⟨by unfold h; linarith, by unfold h; linarith, ?_, ?_⟩
  · have eq : (1/2-1/x)+(1/2-1/y)=1-(x+y)/(x*y) := by
      field_simp [hx.ne',hy.ne'] <;> ring
    rw [eq]
    unfold S
    have H := (div_le_div_of_nonneg_right hm (mul_nonneg hx.le hy.le)).trans
      (div_le_div_of_nonneg_left (show 0≤M by norm_num [M]) (by norm_num) hxy)
    linarith only [H]
  · have eq : (1/2-1/x)*(1/2-1/y)=1/4-(x+y-2)/(2*(x*y)) := by
      field_simp [hx.ne',hy.ne'] <;> ring
    rw [eq]
    unfold P
    have H := (div_le_div_of_nonneg_right (show x+y-2≤M-2 by linarith) (by positivity : 0≤2*(x*y))).trans
      (div_le_div_of_nonneg_left (show 0≤M-2 by norm_num [M]) (by norm_num : (0:ℝ)<16)
        (by linarith : 16≤2*(x*y)))
    linarith only [H]

#print axioms depth_hypotheses_from_box
end OSP.Kuperberg

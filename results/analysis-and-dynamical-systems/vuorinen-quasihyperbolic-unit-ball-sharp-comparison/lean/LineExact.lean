import DimOne
import Boundary
namespace QHyp
open Set Metric
theorem line_boundary {x : ℝ} (hx : 0<deltaB x) :
    infDist x (frontier (ball (0:ℝ) 1))=deltaB x := by
  rw [frontier_ball _ one_ne_zero]
  let y : ℝ := if 0≤x then 1 else -1
  have hy : |y|=1 := by dsimp [y]; split_ifs <;> norm_num
  have H : y∈sphere (0:ℝ) 1 := by simpa [mem_sphere,Real.dist_eq] using hy
  have hD : dist x y=deltaB x := by
    rw [Real.dist_eq,deltaB,Real.norm_eq_abs]
    have h : |x|<1 := by simpa [deltaB,Real.norm_eq_abs,sub_pos] using hx
    dsimp [y]
    split_ifs with h0
    · rw [abs_of_nonneg h0] at h ⊢
      rw [abs_of_nonpos (by linarith : x-1≤0)]; ring
    · have h1 : x<0 := lt_of_not_ge h0
      rw [abs_of_nonpos h1.le] at h ⊢
      rw [abs_of_nonneg (by linarith : 0≤x- -1)]; ring
  apply le_antisymm ((infDist_le_dist_of_mem H (x:=x)).trans_eq hD)
  apply (le_infDist ⟨y,H⟩).mpr
  intro z hz
  have hz' : ‖z‖=1 := by simpa [mem_sphere,dist_eq_norm] using hz
  rw [dist_comm,dist_eq_norm]
  simpa [deltaB,hz'] using norm_sub_norm_le z x

theorem same_side_all {x y : ℝ} (hx : 0<deltaB x) (hy : 0<deltaB y) (hxy : 0≤x*y) :
    k deltaB x y=jB x y := by
  have hpos : ∀ a b : ℝ, 0≤a → 0≤b → 0<deltaB a → 0<deltaB b → k deltaB a b=jB a b := by
    intro a b ha hb hA hB
    have ha1 : a<1 := by simpa [deltaB,Real.norm_eq_abs,abs_of_nonneg ha,sub_pos] using hA
    have hb1 : b<1 := by simpa [deltaB,Real.norm_eq_abs,abs_of_nonneg hb,sub_pos] using hB
    rcases le_total a b with h|h
    · exact same_j ha h hb1
    · rw [k_symm (ball_path hA hB),j_symm a b]
      exact same_j hb h ha1
  by_cases hp : 0≤x
  · by_cases hq : 0≤y
    · exact hpos x y hp hq hx hy
    · have he : x=0 := by
        by_contra hn
        exact (not_lt_of_ge hxy) (mul_neg_of_pos_of_neg (hp.lt_of_ne (Ne.symm hn)) (lt_of_not_ge hq))
      subst x; exact radial hy
  · have hq : y≤0 := by
      by_contra! h
      exact (not_lt_of_ge hxy) (mul_neg_of_neg_of_pos (lt_of_not_ge hp) h)
    have H := hpos (-x) (-y) (by linarith) (by linarith)
      (by simpa [deltaB] using hx) (by simpa [deltaB] using hy)
    simpa only [reflect_k hx hy,j_reflect] using H

theorem opposite_side_all {x y : ℝ} (hx : 0<deltaB x) (hy : 0<deltaB y) (hxy : x*y≤0) :
    k deltaB x y= -Real.log (deltaB x*deltaB y) := by
  have H : ∀ a b : ℝ, a≤0 → 0≤b → 0<deltaB a → 0<deltaB b →
      k deltaB a b= -Real.log (deltaB a*deltaB b) := by
    intro a b ha hb hA hB
    have ha1 : -a<1 := by rw [deltaB,Real.norm_eq_abs,abs_of_nonpos ha] at hA; linarith
    have hb1 : b<1 := by rw [deltaB,Real.norm_eq_abs,abs_of_nonneg hb] at hB; linarith
    have HH := opp_formula hb (show 0≤-a by linarith) hb1 ha1
    rw [neg_neg] at HH
    rw [deltaB,deltaB,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hb,abs_of_nonpos ha,mul_comm]
    exact HH
  rcases le_total x 0 with h|h
  · by_cases h' : 0≤y
    · exact H x y h h' hx hy
    · have hzero : x=0 := by
        by_contra hn
        exact (not_lt_of_ge hxy) (mul_pos_of_neg_of_neg (h.lt_of_ne hn) (lt_of_not_ge h'))
      subst x
      rw [k_symm (ball_path hx hy),mul_comm]
      exact H y 0 (le_of_not_ge h') le_rfl hy hx
  · by_cases h' : y≤0
    · rw [k_symm (ball_path hx hy),mul_comm]; exact H y x h' h hy hx
    · have hzero : x=0 := by
        by_contra hn
        exact (not_lt_of_ge hxy) (mul_pos (h.lt_of_ne (Ne.symm hn)) (lt_of_not_ge h'))
      subst x
      exact H 0 y le_rfl (le_of_not_ge h') hx hy
end QHyp

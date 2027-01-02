import Opposite
import One
namespace QHyp
open Set
theorem j_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    jB x y=jB y x := by unfold jB; rw [norm_sub_rev,min_comm]
theorem m_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    mB x y=mB y x := by unfold mB tRatio; rw [norm_sub_rev,min_comm]
theorem m_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    mB (-x) (-y)=mB x y := by
  unfold mB tRatio deltaB
  rw [show -x- -y=-(x-y) by abel]
  simp only [norm_neg]
theorem j_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    jB (-x) (-y)=jB x y := by
  unfold jB deltaB
  rw [show -x- -y=-(x-y) by abel]
  simp only [norm_neg]
theorem same_j {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b<1) :
    k deltaB a b=jB a b := by
  rw [same_side ha hab hb]
  unfold jB deltaB
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hab),neg_sub,
    Real.norm_eq_abs,abs_of_nonneg ha,Real.norm_eq_abs,abs_of_nonneg (ha.trans hab),
    min_eq_right (by linarith)]
  congr 1; field_simp [show 1-b ≠ 0 by linarith] <;> ring
theorem line_bound {x y : ℝ} (hx : 0<deltaB x) (hy : 0<deltaB y) :
    k deltaB x y≤mB x y := by
  have pos : ∀ a b : ℝ, 0≤a → a≤b → b<1 → k deltaB a b≤mB a b := by
    intro a b ha hab hb
    have H1 : 0<deltaB a := by rw [deltaB,Real.norm_eq_abs,abs_of_nonneg ha]; linarith
    have H2 : 0<deltaB b := by rw [deltaB,Real.norm_eq_abs,abs_of_nonneg (ha.trans hab)]; linarith
    rw [same_j ha hab hb]
    exact m_ge_j H1 H2
  have ordered : ∀ a b : ℝ, 0<deltaB a → 0<deltaB b → a≤b → a+b≥0 →
      k deltaB a b≤mB a b := by
    intro a b ha hb hab hs
    have hb0 : 0≤b := by linarith
    have hb1 : b<1 := by rw [deltaB,Real.norm_eq_abs,abs_of_nonneg hb0] at hb; linarith
    by_cases h : 0≤a
    · exact pos a b h hab hb1
    · have H := opp_compare hb0 (show 0≤-a by linarith) (show -a≤b by linarith) hb1
      simpa using H
  have rflx {a : ℝ} (h : 0<deltaB a) : 0<deltaB (-a) := by simpa [deltaB] using h
  rcases le_total x y with hxy|hyx
  · rcases le_total 0 (x+y) with hsum|hsum
    · exact ordered x y hx hy hxy hsum
    · have H := ordered (-y) (-x) (rflx hy) (rflx hx) (by linarith) (by linarith)
      rw [reflect_k hy hx,m_reflect,k_symm (ball_path hy hx),m_symm y x] at H
      exact H
  · rcases le_total 0 (y+x) with hsum|hsum
    · have H := ordered y x hy hx hyx hsum
      rw [k_symm (ball_path hy hx),m_symm y x] at H
      exact H
    · have H := ordered (-x) (-y) (rflx hx) (rflx hy) (by linarith) (by linarith)
      rw [reflect_k hx hy,m_reflect] at H
      exact H
end QHyp

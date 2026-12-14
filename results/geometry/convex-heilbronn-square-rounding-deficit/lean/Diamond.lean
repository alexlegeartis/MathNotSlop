import Stability
namespace OSP.HeilbronnRounding
open scoped BigOperators

def rot (u : ℝ × ℝ) : ℝ × ℝ := (-u.2,u.1)
def sideVec (a : ℝ) : ℝ × ℝ := (1-a,a)

theorem cross_rot (u v : ℝ × ℝ) : cross (rot u) (rot v)=cross u v := by
  unfold cross rot
  simp
  ring

theorem diamond_one_corner (a b : ℝ) :
    cross (sideVec (1-a)) (rot (sideVec b))=a+b-2*a*b := by
  unfold cross sideVec rot
  simp
  ring

theorem diamond_two_corners (a b : ℝ) :
    cross (sideVec (1-a)) (rot (rot (sideVec b)))=1-a-b := by
  unfold cross sideVec rot
  simp
  ring

theorem one_corner_close {a b δ : ℝ} (ha : 0≤a) (hb : 0≤b) (hd : 0≤δ)
    (hdef : a+b-cross (sideVec (1-a)) (rot (sideVec b))≤2*δ) :
    min a b≤Real.sqrt δ := by
  rw [diamond_one_corner] at hdef
  have H : min a b ^ 2 ≤ a*b := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,pow_two]
      exact mul_le_mul_of_nonneg_left h ha
    · rw [min_eq_right h,pow_two,mul_comm a b]
      exact mul_le_mul_of_nonneg_left h hb
  apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hd]
  linarith only [H,hdef]

theorem two_corners_close {a b δ : ℝ} (ha : 0≤a) (hA : a≤1) (hb : 0≤b) (hB : b≤1)
    (hd : 0≤δ) (hdef : a+1+b-cross (sideVec (1-a)) (rot (rot (sideVec b)))≤2*δ) :
    a≤Real.sqrt δ ∧ b≤Real.sqrt δ := by
  rw [diamond_two_corners] at hdef
  constructor
  · apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hd]
    nlinarith only [hdef,hb,mul_nonneg ha (sub_nonneg.mpr hA)]
  · apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hd]
    nlinarith only [hdef,ha,mul_nonneg hb (sub_nonneg.mpr hB)]

theorem one_corner_small_step {Δ a b : ℝ} (hab : a+b=Δ) :
    Δ-Δ^2/2≤cross (sideVec (1-a)) (rot (sideVec b)) := by
  rw [diamond_one_corner]
  rw [← hab]
  nlinarith only [sq_nonneg (a-b)]

#print axioms one_corner_close
#print axioms two_corners_close
#print axioms one_corner_small_step
end OSP.HeilbronnRounding

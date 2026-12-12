import Families
import Orbit

namespace DynamicalLang
open Height Filter

theorem oncurve_height {K : Type*} [Field K] [AdmissibleAbsValues K]
    (c : ℝ) (hc : 0 ≤ c) (a b X Y : K) (h : Y^2 = X^3+a*X+b) :
    2*hOf c Y ≤ 4*hOf c X + hOf c a + hOf c b +
      2*(c*(totalWeight K)*Real.log 2) := by
  have h0 := hOf_sum_le c hc (X^3+a*X) b
  have h1 := hOf_sum_le c hc (X^3) (a*X)
  have h2 := hOf_mul_le hc a X
  rw [← h,hOf_pow] at h0
  rw [hOf_pow] at h1
  norm_num at h0 h1
  linarith only [h0,h1,h2]

theorem reference_xy_bound {K : Type*} [Field K] [AdmissibleAbsValues K]
    (c : ℝ) (hc : 0 ≤ c) (a b X Y : K) (H J C : ℝ)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hC : 0 ≤ C)
    (coords : Y^2 = X^3+a*X+b)
    (hA : hOf c a ≤ C*(1+J)) (hB : hOf c b ≤ C*(1+J))
    (logs : c*(totalWeight K)*Real.log 2 ≤ C)
    (q : ℕ → ℝ) (q₀ : q 0 = hOf c X)
    (step : ∀ n, 4*q n - C*(1+J) ≤ q (n+1))
    (lim : Tendsto (fun n => q n/(4:ℝ)^n) atTop (nhds (2*H))) :
    let M := (6+5*C)*(1+J+H)
    hOf c X ≤ M ∧ hOf c Y ≤ M ∧ hOf c a ≤ M ∧ hOf c b ≤ M := by
  have hCJ : 0 ≤ C*(1+J) := by positivity
  have hJ' := mul_nonneg hC hJ
  have hH' := mul_nonneg hC hH
  have XX := naive_le_canonical q (C*(1+J)) (2*H) hCJ step lim
  rw [q₀] at XX
  have YY := oncurve_height c hc a b X Y coords
  dsimp
  constructor
  · nlinarith only [XX,hJ',hH',hH,hJ,hC]
  constructor
  · nlinarith only [YY,XX,hA,hB,logs,hJ',hH',hH,hJ,hC]
  constructor
  · nlinarith only [hA,hJ',hH',hH,hJ,hC]
  · nlinarith only [hB,hJ',hH',hH,hJ,hC]

#print axioms reference_xy_bound

end DynamicalLang

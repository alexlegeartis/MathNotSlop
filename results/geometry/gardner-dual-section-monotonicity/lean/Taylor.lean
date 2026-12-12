import Sign

namespace GardnerSection

/-- Composition of second-order expansions, with a uniform cubic bound. -/
theorem taylor_compose {t u y a b c d g₀ A B C R : ℝ} (ht : |t| ≤ 1)
    (hA : |a| ≤ A) (hB : |b| ≤ B) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hu : |u-a*t-b*t^2| ≤ C* |t|^3)
    (hy : |y-g₀-c*u-d*u^2| ≤ R* |u|^3) :
    |y-g₀-(c*a)*t-(c*b+d*a^2)*t^2| ≤
      (R*(A+B+C)^3+|c| *C+|d| *(B+C)*(2*A+B+C))* |t|^3 := by
  let T := |t|
  have hT : 0 ≤ T := abs_nonneg _
  have hAn := (abs_nonneg a).trans hA
  have hBn := (abs_nonneg b).trans hB
  have hAterm : |a*t| ≤ A*T := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hA hT
  have hBterm : |b*t^2| ≤ B*T^2 := by rw [abs_mul,abs_pow]; exact mul_le_mul_of_nonneg_right hB (by positivity)
  have hT2 : T^2 ≤ T := by nlinarith [mul_nonneg hT (sub_nonneg.mpr ht)]
  have hT3 : T^3 ≤ T^2 := by nlinarith [mul_nonneg (sq_nonneg T) (sub_nonneg.mpr ht)]
  have h1 : |u-a*t| ≤ (B+C)*T^2 := by
    calc
      _ ≤ |u-a*t-b*t^2| + |b*t^2| := by simpa only [sub_zero] using (abs_sub_le (u-a*t) (b*t^2) 0)
      _ ≤ C*T^3+B*T^2 := add_le_add hu hBterm
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hT3 hC]
  have h2 : |u| ≤ (A+B+C)*T := by
    calc
      _ ≤ |u-a*t|+|a*t| := by
        simpa using (abs_sub_le u (a*t) 0)
      _ ≤ (B+C)*T^2+A*T := add_le_add h1 hAterm
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hT2 (add_nonneg hBn hC)]
  have h3 : |u+a*t| ≤ (2*A+B+C)*T := by
    calc
      _ ≤ |u|+|a*t| := abs_add_le _ _
      _ ≤ (A+B+C)*T+A*T := add_le_add h2 hAterm
      _ = _ := by ring
  have h4 : |u^2-a^2*t^2| ≤ (B+C)*(2*A+B+C)*T^3 := by
    rw [show u^2-a^2*t^2=(u-a*t)*(u+a*t) by ring,abs_mul]
    calc
      _ ≤ ((B+C)*T^2)*((2*A+B+C)*T) := mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hc : |c*(u-a*t-b*t^2)| ≤ |c| *(C*T^3) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu (abs_nonneg c)
  have hd : |d*(u^2-a^2*t^2)| ≤ |d| *((B+C)*(2*A+B+C)*T^3) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h4 (abs_nonneg d)
  have hRr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h2 3) hR
  change _ ≤ (R*(A+B+C)^3+|c| *C+|d| *(B+C)*(2*A+B+C))*T^3
  rw [show y-g₀-(c*a)*t-(c*b+d*a^2)*t^2 =
    (y-g₀-c*u-d*u^2)+c*(u-a*t-b*t^2)+d*(u^2-a^2*t^2) by ring]
  calc
    _ ≤ |y-g₀-c*u-d*u^2| + |c*(u-a*t-b*t^2)| + |d*(u^2-a^2*t^2)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ R*((A+B+C)*T)^3 + |c| *(C*T^3) + |d| *((B+C)*(2*A+B+C)*T^3) :=
      add_le_add (add_le_add (hy.trans hRr) hc) hd
    _ = _ := by ring

#print axioms taylor_compose
end GardnerSection

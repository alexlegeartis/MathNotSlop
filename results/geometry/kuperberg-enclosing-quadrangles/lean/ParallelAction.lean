import ParallelQuad
import Choice

namespace OSP.Kuperberg
open MeasureTheory Set

theorem parallel_action_saving {a b u v : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hu : |u|≤2*D) (hv : |v|≤2*D) :
    ∃ s : ℝ, |s|=k/(1/2+D) ∧
      (1+a+s*u)*(1+b-s*v)/(1+s^2) ≤ 1-parallelGain+a+b+a*b := by
  let c := k/(1/2+D)
  let f (s : ℝ) := (1+a+s*u)*(1+b-s*v)/(1+s^2)
  have hc : 0≤c := by norm_num [c,k,D]
  have hD : 0≤2*D := by norm_num [D]
  have hvp : -(4*D^2) ≤ u*v := by
    have H := mul_le_mul hu hv (abs_nonneg _) hD
    rw [←abs_mul] at H
    have h := (abs_le.mp H).1
    nlinarith only [h]
  have hprod : 0≤(1+a)*(1+b)-1 := by
    nlinarith only [ha,hb,mul_nonneg ha hb]
  have hbnd : (f c+f (-c))/2≤1-parallelGain+a+b+a*b := by
    have he : (f c+f (-c))/2=((1+a)*(1+b)-c^2*u*v)/(1+c^2) := by
      simpa only [f, neg_sq, sub_neg_eq_add, neg_mul, ←sub_eq_add_neg] using
        parallel_average c a b u v
    rw [he]
    change _ ≤ 1-c^2*(1-4*D^2)/(1+c^2)+a+b+a*b
    have hden : 0<1+c^2 := by positivity
    apply (div_le_iff₀ hden).mpr
    have e : (1-c^2*(1-4*D^2)/(1+c^2)+a+b+a*b)*(1+c^2) =
      (1+a)*(1+b)+c^2*(a+b+a*b+4*D^2) := by
      field_simp [hden.ne'] <;> ring
    rw [e]
    have hmul := mul_nonneg (sq_nonneg c) (show 0≤u*v+(a+b+a*b+4*D^2) by
      nlinarith only [hvp,hprod])
    nlinarith only [hmul]
  by_cases h : f c≤1-parallelGain+a+b+a*b
  · exact ⟨c,abs_of_nonneg hc,h⟩
  · refine ⟨-c,by rw [abs_neg,abs_of_nonneg hc],?_⟩
    change f (-c)≤_
    linarith only [hbnd,lt_of_not_ge h]

#print axioms parallel_action_saving
end OSP.Kuperberg

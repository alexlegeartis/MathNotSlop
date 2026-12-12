import Bounds

namespace DynamicalLang
open Height Filter

theorem twist_point_model
    {K L : Type*} [Field K] [Field L] [AdmissibleAbsValues K] [AdmissibleAbsValues L]
    (f : K →+* L) (A B a b x : K) (X Y : L)
    (cK cL H J C δ : ℝ) (hcK : 0 ≤ cK) (hcL : 0 ≤ cL)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hC : 0 ≤ C)
    (compat : ∀ r : K, hOf cL (f r) = hOf cK r)
    (hc : TwistCoordinates f A B a b X Y)
    (coords : Y^2 = X^3+f a*X+f b)
    (hA : hOf cK a ≤ C*(1+J)) (hB : hOf cK b ≤ C*(1+J))
    (logs : cL*(totalWeight L)*Real.log 2 ≤ C)
    (constants : hOf cK (-16:K)+hOf cK (4:K)+hOf cK (27:K)+
       cK*(Height.totalWeight K)*Real.log 2 ≤ C)
    (q : ℕ → ℝ) (q₀ : q 0 = hOf cL X)
    (step : ∀ n, 4*q n - C*(1+J) ≤ q (n+1))
    (lim : Tendsto (fun n => q n/(4:ℝ)^n) atTop (nhds (2*H)))
    (localInputs : ∀ v : K, v ≠ 0 →
       LocalData (hOf cK (scaled A B v).1) (hOf cK (scaled A B v).2)
         (hOf cK (shortDisc (scaled A B v).1 (scaled A B v).2)) δ)
    (newq : K → ℕ → ℝ)
    (newq₀ : ∀ v, v ≠ 0 → newq v 0 = hOf cK (x*v^2))
    (newstep : ∀ v, v ≠ 0 → ∀ n, 4*newq v n -
      C*(1+hOf cK (scaled A B v).1+hOf cK (scaled A B v).2) ≤ newq v (n+1))
    (newlim : ∀ v, v ≠ 0 →
      Tendsto (fun n => newq v n/(4:ℝ)^n) atTop (nhds (2*H))) :
    let M := (6+5*C)*(1+J+H)
    ∃ (v : K), v ≠ 0 ∧ hOf cK (scaled A B v).1 ≤ 12*M ∧
                         hOf cK (scaled A B v).2 ≤ 12*M ∧
                         hOf cK (x*v^2) ≤ 2*H+C*(1+24*M)/3 ∧ δ ≤ C+348*M := by
  let M := (6+5*C)*(1+J+H)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have ha : hOf cL (f a) ≤ C*(1+J) := by simpa only [compat a] using hA
  have hb : hOf cL (f b) ≤ C*(1+J) := by simpa only [compat b] using hB
  have hxy := reference_xy_bound cL hcL (f a) (f b) X Y H J C hH hJ hC
    coords ha hb logs q q₀ step lim
  dsimp at hxy
  obtain ⟨v,hv,h1,h2,hd⟩ :=
    twist_disc_and_coefficients f A B a b X Y cK cL M C δ hcK hcL hM compat hc
      hxy.1 hxy.2.1 ⟨by simpa only [compat a] using hxy.2.2.1,
                      by simpa only [compat b] using hxy.2.2.2⟩ constants localInputs
  refine ⟨v,hv,h1,h2,?_,hd⟩
  have hp : ∀ n, 4*newq v n-C*(1+24*M) ≤ newq v (n+1) := by
    intro n
    have H := mul_le_mul_of_nonneg_left (show 1+hOf cK (scaled A B v).1+
      hOf cK (scaled A B v).2 ≤ 1+24*M by linarith only [h1,h2]) hC
    linarith only [H,newstep v hv n]
  have hbnd := naive_le_canonical (newq v) (C*(1+24*M)) (2*H) (by positivity) hp
    (newlim v hv)
  rwa [newq₀ v hv] at hbnd

#print axioms twist_point_model
end DynamicalLang

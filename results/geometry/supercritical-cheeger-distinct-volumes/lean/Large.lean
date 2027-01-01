import Gap
open Set Filter Topology MeasureTheory
namespace CS
noncomputable section

/-- IV-2328 draft: integer exponent comparison using ordinary Cheeger h>0,
    avoiding any uniform real-exponent asymptotic. -/
theorem eventuallyLarge {h V M P : ℝ} (hh : 0 < h) (hv : 0 < V)
    (hm : V < M) : ∃ p : ℝ, 1 < p ∧ ∀ v w : ℝ, 0 < v → v ≤ V → h*v ≤ w →
      P / M^p < w / v^p := by
  have mp := hv.trans hm
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (P/(h*M))
    ((one_lt_div hv).mpr hm)
  let k := n+1
  have hratio : P/(h*M) < (M/V)^k :=
    hn.trans_le (pow_le_pow_right₀ ((one_lt_div hv).mpr hm).le (Nat.le_succ n))
  refine ⟨((k+1:ℕ) : ℝ), ?_, ?_⟩
  · exact_mod_cast (show 1 < k+1 by unfold k; omega)
  intro v w vp vV hw
  have hpow : P * V^k < h * M^(k+1) := by
    rw [div_pow] at hratio
    have H := (div_lt_div_iff₀ (by positivity : 0 < h*M)
      (by positivity : 0 < V^k)).mp hratio
    calc
      _ < M^k*(h*M) := H
      _ = h*M^(k+1) := by rw [pow_succ]; ring
  rw [Real.rpow_natCast, Real.rpow_natCast]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  by_cases hp : 0 ≤ P
  · calc
      _ = P*v^k*v := by rw [pow_succ v]; ring
      _ ≤ P*V^k*v := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ vp.le vV k) hp) vp.le
      _ < h*M^(k+1)*v := mul_lt_mul_of_pos_right hpow vp
      _ = h*v*M^(k+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hw (by positivity)
  · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos (lt_of_not_ge hp) (by positivity))
      (mul_nonneg ((mul_pos hh vp).le.trans hw) (by positivity))

lemma large_volume (priorI : IsoInput) (hΩ : Adm Ω Ω) (h1 : MinF Ω kappa E1)
    {H : Set Point} (hH : Cheeger Ω 1 H) :
    ∃ p : ℝ,1<p ∧ ∀ E,Cheeger Ω p E → V1<area E := by
  obtain ⟨p,hp,hcmp⟩ := eventuallyLarge (ratio_pos priorI hH.1) (area_pos h1.1) V1_lt_M (P:=perimeter Ω)
  refine ⟨p,hp,?_⟩
  intro E hE
  by_contra! hv
  have hh := hH.2 E hE.1
  rw [ratio_one (E:=E)] at hh
  have H := hcmp (area E) (perimeter E) (area_pos hE.1) hv ((le_div_iff₀ (area_pos hE.1)).mp hh)
  exact (not_lt_of_ge (hE.2 Ω hΩ)) H
end
end CS

import ModelAssembly

open scoped BigOperators
namespace DynamicalLang

/-- Finite local support adapted to one short model. The two coefficient bounds
    and discriminant bound are the finite-place parts of absolute Weil height. -/
structure LocalData (A B Δ δ : ℝ) where
  n : ℕ
  w : Fin n → ℝ
  va : Fin n → ℤ
  vb : Fin n → ℤ
  vd : Fin n → ℤ
  vmin : Fin n → ℤ
  hw : ∀ i, 0 ≤ w i
  minimal : ∀ i, vmin i ≤ vd i + 12 * max 0 (max (-va i) (-vb i))
  boundA : ∑ i, w i * (max 0 (-va i) : ℤ) ≤ A
  boundB : ∑ i, w i * (max 0 (-vb i) : ℤ) ≤ B
  boundD : ∑ i, w i * (max 0 (vd i) : ℤ) ≤ Δ
  normDisc : δ = ∑ i, w i * (vmin i : ℝ)

theorem local_norm_bound {A B Δ δ : ℝ} (v : LocalData A B Δ δ) :
    δ ≤ Δ+12*A+12*B := by
  rw [v.normDisc]
  exact weighted_disc_bound Finset.univ v.w v.va v.vb v.vd v.vmin A B Δ
    (fun i _ => v.hw i) (fun i _ => v.minimal i) v.boundA v.boundB v.boundD

/-- All values are checked on actual field coefficients, with two height
normalizations so they agree on the image of the base field. -/
theorem twist_disc_and_coefficients
    {K L : Type*} [Field K] [Field L]
    [Height.AdmissibleAbsValues K] [Height.AdmissibleAbsValues L]
    (f : K →+* L) (A B a b : K) (X Y : L)
    (cK cL M C δ : ℝ) (hcK : 0 ≤ cK) (hcL : 0 ≤ cL) (hM : 0 ≤ M)
    (compat : ∀ r : K, hOf cL (f r) = hOf cK r)
    (hc : TwistCoordinates f A B a b X Y)
    (hX : hOf cL X ≤ M) (hY : hOf cL Y ≤ M)
    (href : hOf cK a ≤ M ∧ hOf cK b ≤ M)
    (constants : hOf cK (-16:K)+hOf cK (4:K)+hOf cK (27:K)+
       cK*(Height.totalWeight K)*Real.log 2 ≤ C)
    (localInputs : ∀ v : K, v ≠ 0 →
       LocalData (hOf cK (scaled A B v).1) (hOf cK (scaled A B v).2)
         (hOf cK (shortDisc (scaled A B v).1 (scaled A B v).2)) δ) :
    ∃ (v : K), v ≠ 0 ∧ hOf cK (scaled A B v).1 ≤ 12*M ∧
                         hOf cK (scaled A B v).2 ≤ 12*M ∧ δ ≤ C+348*M := by
  obtain ⟨v,hv,h1,h2⟩ :=
    bounded_twist_coefficients f A B a b X Y cK cL M hcK hcL hM compat hc hX hY href
  have hd := local_norm_bound (localInputs v hv)
  have he := shortDisc_height cK hcK (scaled A B v).1 (scaled A B v).2
  exact ⟨v,hv,h1,h2,by linarith only [hd,he,h1,h2,constants]⟩

#print axioms twist_disc_and_coefficients
end DynamicalLang

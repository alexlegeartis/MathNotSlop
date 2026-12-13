import Tilts
import Mathlib.Tactic.FinCases

namespace OSP.Kuperberg

noncomputable def singleGain (d o : ℝ) : ℝ := d*o/(1/2+o)
noncomputable def adjGain (d e : ℝ) : ℝ :=
  (d*e)*(1/2-δ)^2/((1/2+δ)^2+d*e)
noncomputable def parallelGain : ℝ :=
  ((k/(1/2+D))^2*(1-4*D^2))/(1+(k/(1/2+D))^2)

theorem ratio_mono {c a b : ℝ} (hc : 0<c) (ha : 0≤a) (hab : a≤b) :
    a/(c+a)≤b/(c+b) := by
  apply (div_le_div_iff₀ (by linarith : 0<c+a) (by linarith : 0<c+b)).mpr
  nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hab)]

theorem singleGain_mono {d₀ d₁ o₀ o₁ : ℝ}
    (hd₀ : 0≤d₀) (hd : d₀≤d₁) (ho₀ : 0≤o₀) (ho : o₀≤o₁) :
    singleGain d₀ o₀≤singleGain d₁ o₁ := by
  unfold singleGain
  rw [mul_div_assoc,mul_div_assoc]
  exact mul_le_mul hd (ratio_mono (by norm_num) ho₀ ho) (by positivity) (hd₀.trans hd)

theorem adjGain_mono {d e : ℝ} (hJ : J≤d*e) :
    J*(1/2-δ)^2/((1/2+δ)^2+J)≤adjGain d e := by
  have jp : 0≤J := by norm_num [J,P,h,k,S,L,M]
  have dp : 0<(1/2+δ)^2 := by norm_num [δ]
  have rat := ratio_mono dp jp hJ
  unfold adjGain
  rw [mul_comm J, mul_comm (d*e),mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left rat (sq_nonneg _)

theorem depth_saving_choice (d o : Fin 4 → ℝ) {a b : ℝ}
    (hR : d 1≤d 0) (hT : d 3≤d 2)
    (hax : a=(d 0+d 1)/2) (hay : b=(d 2+d 3)/2)
    (ha : h≤a) (hb : h≤b) (hs : S≤a+b) (hp : P≤a*b) :
    (∃ i : Fin 4, 7/500<singleGain (d i) (o i)) ∨
    ((∀ i, k≤d i) ∧ (∀ i, o i≤D) ∧ 7/500<parallelGain) ∨
    (o 0≤δ ∧ o 2≤δ ∧ 7/500<adjGain (d 0) (d 2)) := by
  have wk : 0≤k := by norm_num [k]
  have wh : 0≤h := by norm_num [h,L]
  have wD : 0≤D := by norm_num [D]
  have wδ : 0≤δ := by norm_num [δ]
  have r : a≤d 0 := by linarith
  have t : b≤d 2 := by linarith
  by_cases hd : ∀ i, k≤d i
  · by_cases ho : ∀ i, o i≤D
    · exact Or.inr (Or.inl ⟨hd,ho,by norm_num [parallelGain,k,D]⟩)
    · push_neg at ho
      obtain ⟨i,hi⟩ := ho
      exact Or.inl ⟨i,(show (7/500:ℝ)<singleGain k D by norm_num [singleGain,k,D]).trans_le
        (singleGain_mono wk (hd i) wD hi.le)⟩
  · have hsmall : d 1<k ∨ d 3<k := by
      by_contra! hno
      apply hd
      intro i
      fin_cases i <;> first | exact hno.1.trans hR | exact hno.1 | exact hno.2.trans hT | exact hno.2
    have hprod : J≤d 0*d 2 := by
      rcases hsmall with hsmall | hsmall
      · exact deeper_with_shallow ha hb hs hp (by linarith [hax]) t
      · rw [mul_comm]
        exact deeper_with_shallow hb ha (by linarith [hs]) (by simpa [mul_comm a b] using hp)
          (by linarith [hay]) r
    by_cases h0 : o 0≤δ
    · by_cases h2 : o 2≤δ
      · exact Or.inr (Or.inr ⟨h0,h2,
          (show (7/500:ℝ)<J*(1/2-δ)^2/((1/2+δ)^2+J) by norm_num [J,P,h,k,S,δ,L,M]).trans_le
          (adjGain_mono hprod)⟩)
      · exact Or.inl ⟨2,(show (7/500:ℝ)<singleGain h δ by norm_num [singleGain,h,L,δ]).trans_le
          (singleGain_mono wh (hb.trans t) wδ (le_of_not_ge h2))⟩
    · exact Or.inl ⟨0,(show (7/500:ℝ)<singleGain h δ by norm_num [singleGain,h,L,δ]).trans_le
        (singleGain_mono wh (ha.trans r) wδ (le_of_not_ge h0))⟩
#print axioms depth_saving_choice
end OSP.Kuperberg

module
public import Base
@[expose] public section
namespace DH

/-- All arrival times and bridge durations below are divided by the
common long scale m^8. δ=1/m, old delay O(δ^4), mark errors O(δ²),
and signed bridge correction ±δ. -/
structure Approx (lam : ℝ) (b : Band) (δ : ℝ) (main side : Bool) (u v w : ℝ) : Prop where
  uerr : |u-1/rate lam main|≤2*δ^2
  verr : |v-b.α/rate lam side|≤2*δ^2
  werr : |w-(b.β+b.σ*δ)|≤2*δ^2

theorem approx_forward {lam : ℝ} (hlam : 1≤lam) {b : Band} {δ u v w : ℝ}
    (h : Approx lam b δ false true u v w) :
    |(u+w-v)-(1+b.β-b.α/lam+b.σ*δ)|≤6*δ^2 ∧
    |(v+w/lam-u)-((b.α+b.β)/lam-1+b.σ/lam*δ)|≤6*δ^2 := by
  have hu := abs_le.mp h.uerr
  have hv := abs_le.mp h.verr
  have hw := abs_le.mp h.werr
  simp [rate] at hu hv
  have hl : 0<lam := by linarith
  have hdiv : |(w-(b.β+b.σ*δ))/lam|≤2*δ^2 := by
    rw [abs_div,abs_of_pos hl]
    exact (div_le_iff₀ hl).mpr (h.werr.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hlam) (sq_nonneg δ)]))
  have hwd := abs_le.mp hdiv
  have hwde : (w-(b.β+b.σ*δ))/lam=w/lam-b.β/lam-(b.σ/lam)*δ := by ring
  rw [hwde] at hwd
  constructor
  · apply abs_le.mpr
    constructor <;> linarith
  · apply abs_le.mpr
    rw [add_div]
    constructor <;> linarith

theorem approx_reverse {lam : ℝ} (hlam : 1≤lam) {b : Band} {δ u v w : ℝ}
    (h : Approx lam b δ true false u v w) :
    |(v-(u+w/lam))-(b.α-(1+b.β)/lam-b.σ/lam*δ)|≤6*δ^2 := by
  have hu := abs_le.mp h.uerr
  have hv := abs_le.mp h.verr
  simp [rate] at hu hv
  have hl : 0<lam := by linarith
  have hdiv : |(w-(b.β+b.σ*δ))/lam|≤2*δ^2 := by
    rw [abs_div,abs_of_pos hl]
    exact (div_le_iff₀ hl).mpr (h.werr.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hlam) (sq_nonneg δ)]))
  have hwd := abs_le.mp hdiv
  have hwde : (w-(b.β+b.σ*δ))/lam=w/lam-b.β/lam-(b.σ/lam)*δ := by ring
  rw [hwde] at hwd
  apply abs_le.mpr
  rw [add_div,one_div]
  constructor <;> linarith

/-- A nonzero leading coefficient dominates the correction and error. -/
theorem leading_positive {a k : ℝ} (ha : 0<a) :
    ∃ η>0,∀ δ : ℝ,0<δ → δ<η → ∀ t : ℝ, |t-(a+k*δ)|≤6*δ^2 → 0<t := by
  let η := min 1 (a/(|k|+7))
  have hk : 0 < |k| + 7 := by positivity
  have hη : 0<η := lt_min (by norm_num) (div_pos ha hk)
  refine ⟨η,hη,?_⟩
  intro δ hδ hδ' t ht
  have h1 : δ<1 := hδ'.trans_le (min_le_left _ _)
  have h2 : δ<a/(|k|+7) := hδ'.trans_le (min_le_right _ _)
  have hb := (lt_div_iff₀ hk).mp h2
  have h3 : 6*δ^2≤6*δ := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr h1.le)]
  have h4 : -(|k| * δ)≤k*δ := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le k) hδ.le
    linarith
  have h5 := (abs_le.mp ht).1
  nlinarith

theorem leading_negative {a k : ℝ} (ha : a<0) :
    ∃ η>0,∀ δ : ℝ,0<δ → δ<η → ∀ t : ℝ, |t-(a+k*δ)|≤6*δ^2 → t<0 := by
  obtain ⟨η,hη,h⟩ := leading_positive (a:=-a) (k:=-k) (by linarith)
  refine ⟨η,hη,fun δ hδ hδ' t ht=>?_⟩
  have he : |(-t)-(-a+(-k)*δ)|≤6*δ^2 := by
    rw [show -t-(-a+-k*δ)=-(t-(a+k*δ)) by ring,abs_neg]
    exact ht
  linarith [h δ hδ hδ' (-t) he]

/-- At a zero leading term, the signed correction determines the sign. -/
theorem correction_positive {k : ℝ} (hk : 0<k) :
    ∃ η>0,∀ δ : ℝ,0<δ → δ<η → ∀ t : ℝ, |t-(0+k*δ)|≤6*δ^2 → 0<t := by
  refine ⟨k/6,by positivity,?_⟩
  intro δ hδ hδ' t ht
  have hh : 6*δ^2<k*δ := by nlinarith [mul_pos (by linarith : 0<k-6*δ) hδ]
  linarith [(abs_le.mp ht).1]
theorem correction_negative {k : ℝ} (hk : k<0) :
    ∃ η>0,∀ δ : ℝ,0<δ → δ<η → ∀ t : ℝ, |t-(0+k*δ)|≤6*δ^2 → t<0 := by
  obtain ⟨η,hη,h⟩ := correction_positive (k:=-k) (by linarith)
  refine ⟨η,hη,fun δ hδ hδ' t ht=>?_⟩
  have he : |-t-(0+-k*δ)|≤6*δ^2 := by
    rw [show -t-(0+-k*δ)=-(t-(0+k*δ)) by ring,abs_neg]
    exact ht
  linarith [h δ hδ hδ' (-t) he]

#print axioms DH.leading_positive
#print axioms DH.correction_positive
end DH

import Mean

namespace GardnerSection
open MeasureTheory

noncomputable def normMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (V : ℝ → Ω → ℝ) (j r t : ℝ) :=
  Real.rpow (∫ w, Real.rpow (V t w) r ∂μ) (1/(r*j))

def PowTaylor (s δ R : ℝ) : Prop :=
  ∀ u, |u| ≤ δ → |Real.rpow (1+u) s - 1 - s*u - (s*(s-1)/2)*u^2| ≤ R*|u|^3

set_option maxHeartbeats 1000000 in
theorem norm_moment_expansion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {V : ℝ → Ω → ℝ} {a b : Ω → ℝ}
    {n j r δ A B C D E : ℝ} (hj : 0 < j) (hr : 0 < r)
    (hδ : 0 < δ) (hD : 0 < D) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (ha : Integrable a μ) (hb : Integrable b μ)
    (ha2 : Integrable (fun w => (a w)^2) μ)
    (haB : ∀ᵐ w ∂μ, |a w| ≤ A) (hbB : ∀ᵐ w ∂μ, |b w| ≤ B)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (meanA : ∫ w, a w ∂μ = 0)
    (meanB : ∫ w, b w ∂μ = j*(j-1)/2 * U n)
    (meanA2 : ∫ w, (a w)^2 ∂μ = sqmom n j)
    (hf : ∀ t, |t| < δ → Integrable (fun w => Real.rpow (V t w) r) μ)
    (err : ∀ t, |t| < δ → ∀ᵐ w ∂μ,
      |V t w-1-a w*t-b w*t^2| ≤ C*|t|^3)
    (mainTaylor : PowTaylor r D E)
    (outerTaylor : PowTaylor (1/(r*j)) D E) :
    ∃ η > 0, ∃ L ≥ 0, ∀ t, |t| < η →
      |normMoment μ V j r t-1-sectionCoeff n j r*t^2| ≤ L*|t|^3 := by
  let c := r*(r-1)/2
  let L₁ := E*(A+B+C)^3+|r| *C+|c| *(B+C)*(2*A+B+C)
  have hL₁ : 0 ≤ L₁ := by dsimp [L₁]; positivity
  let F := r*(j*(j-1)/2 * U n)+c*sqmom n j
  let η := min (min δ 1) (min (D/(A+B+C+1)) (D/(|F|+L₁+1)))
  have hden₁ : 0 < A+B+C+1 := by positivity
  have hden₂ : 0 < |F|+L₁+1 := by positivity
  have hη : 0 < η := lt_min (lt_min hδ zero_lt_one)
    (lt_min (div_pos hD hden₁) (div_pos hD hden₂))
  let s := 1/(r*j)
  let d := s*(s-1)/2
  let L₂ := E*(0+|F|+L₁)^3+|s| *L₁+|d| *(|F|+L₁)*(2*0+|F|+L₁)
  refine ⟨η,hη,L₂,by dsimp [L₂]; positivity,?_⟩
  intro t ht
  have htδ : |t| < δ := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht1 : |t| ≤ 1 := ht.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htD₁ : |t| *(A+B+C+1) < D :=
    (lt_div_iff₀ hden₁).mp (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have htD₂ : |t| *(|F|+L₁+1) < D :=
    (lt_div_iff₀ hden₂).mp (ht.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hp2 : |t|^2 ≤ |t| := by nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr ht1)]
  have hp3 : |t|^3 ≤ |t| := by nlinarith [mul_nonneg (sq_nonneg |t|) (sub_nonneg.mpr ht1)]
  have absV : ∀ᵐ w ∂μ, |Real.rpow (V t w) r - 1 - t*(r*a w) -
      t^2*(r*b w+c*(a w)^2)| ≤ L₁*|t|^3 := by
    filter_upwards [haB,hbB,err t htδ] with w haw hbw hV
    let u := V t w-1
    have hu : |u| ≤ D := by
      have hb₁ : |a w*t| ≤ A*|t| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right haw (abs_nonneg _)
      have hb₂ : |b w*t^2| ≤ B*|t|^2 := by
        rw [abs_mul,abs_pow]
        exact mul_le_mul_of_nonneg_right hbw (by positivity)
      calc
        |u| ≤ |u-a w*t-b w*t^2|+|a w*t|+|b w*t^2| := by
          have h := abs_add_le (u-a w*t-b w*t^2+a w*t) (b w*t^2)
          have hh := abs_add_le (u-a w*t-b w*t^2) (a w*t)
          rw [show u-a w*t-b w*t^2+a w*t+b w*t^2=u by ring] at h
          exact h.trans (add_le_add hh le_rfl)
        _ ≤ C*|t|^3+A*|t|+B*|t|^2 := by exact add_le_add (add_le_add hV hb₁) hb₂
        _ ≤ D := by nlinarith [mul_le_mul_of_nonneg_left hp2 hB,
          mul_le_mul_of_nonneg_left hp3 hC,abs_nonneg t]
    have hy := mainTaylor u hu
    have eqV : 1+u = V t w := by dsimp [u]; ring
    rw [eqV] at hy
    have he := taylor_compose (t:=t) (u:=u) (y:=Real.rpow (V t w) r)
      (g₀:=1) (c:=r) (d:=c) ht1 haw hbw hC hE hV hy
    rw [mul_comm t (r*a w),mul_comm (t^2) (r*b w+c*(a w)^2)]
    exact he
  let Z := ∫ w, Real.rpow (V t w) r ∂μ
  have hZ : |Z-1-F*t^2| ≤ L₁*|t|^3 :=
    coefficient_in_average μ ha hb ha2 (hf t htδ) meanA meanB meanA2 absV
  let u := Z-1
  have hu : |u| ≤ D := by
    have hh := abs_add_le (Z-1-F*t^2) (F*t^2)
    rw [show Z-1-F*t^2+F*t^2=u by dsimp [u]; ring,abs_mul,abs_pow] at hh
    nlinarith [hh,hZ,mul_le_mul_of_nonneg_left hp2 (abs_nonneg F),
      mul_le_mul_of_nonneg_left hp3 hL₁,abs_nonneg t]
  have hy := outerTaylor u hu
  have eqZ : 1+u=Z := by dsimp [u]; ring
  rw [eqZ] at hy
  have hz : |u-0*t-F*t^2| ≤ L₁*|t|^3 := by simpa [u] using hZ
  have he := taylor_compose (t:=t) (u:=u) (y:=Real.rpow Z s) (g₀:=1)
    (a:=0) (b:=F) (A:=0) (B:=|F|) (c:=s) (d:=d)
    ht1 (by simp) le_rfl hL₁ hE hz hy
  have hc : s*F=sectionCoeff n j r := by
    dsimp [s,F,c,sectionCoeff]
    field_simp [hr.ne',hj.ne']
  simpa only [L₂,mul_zero,zero_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero,hc,
    normMoment,Z,s] using he

theorem strict_from_moment_expansions (M K : ℝ → ℝ) (a b : ℝ)
    (hab : b < a)
    (hM : ∃ η > 0, ∃ L ≥ 0, ∀ t, |t| < η → |M t-1-a*t^2| ≤ L*|t|^3)
    (hK : ∃ η > 0, ∃ L ≥ 0, ∀ t, |t| < η → |K t-1-b*t^2| ≤ L*|t|^3) :
    ∃ ε > 0, ∀ t, 0 < |t| → |t| < ε → K t < M t := by
  obtain ⟨η,hη,L,hL,hM⟩ := hM
  obtain ⟨ζ,hζ,R,hR,hK⟩ := hK
  have E : ∀ t, |t| < min η ζ →
      |(fun t => K t-M t) t - (b-a)*t^2| ≤ (R+L)*|t|^3 := by
    intro t ht
    have hm := hM t (ht.trans_le (min_le_left _ _))
    have hk := hK t (ht.trans_le (min_le_right _ _))
    change |K t - M t - (b-a)*t^2| ≤ _
    rw [show K t-M t-(b-a)*t^2=(K t-1-b*t^2)-(M t-1-a*t^2) by ring]
    exact (abs_sub _ _).trans (by linarith only [hm,hk])
  obtain ⟨ε,hε,H⟩ := strict_near_zero (fun t => K t-M t) (b-a) (R+L)
    (min η ζ) (lt_min hη hζ) (sub_neg.mpr hab) (add_nonneg hR hL) E
  exact ⟨ε,hε,fun t ht hs => sub_neg.mp (H t ht hs)⟩

#print axioms strict_from_moment_expansions
#print axioms norm_moment_expansion
end GardnerSection

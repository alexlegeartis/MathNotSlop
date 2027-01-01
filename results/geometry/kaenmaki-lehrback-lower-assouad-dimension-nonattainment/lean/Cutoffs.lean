import RayMass
namespace LowerAssouad
open Set MeasureTheory
noncomputable section

/-- Lower regularity with an arbitrary finite positive upper-radius cutoff. -/
def regAt {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X)
    (R₀ t : ℝ) : Prop :=
  0≤t ∧ ∃ C≥1, ∀ (x : X) (r R : ℝ), 0<r → r<R → R<R₀ →
    μ.real (Metric.closedBall x r)≤C*(r/R)^t*μ.real (Metric.closedBall x R)

/-- The admissible set is invariant under changing positive finite cutoffs. -/
theorem regAt_change {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {A B t : ℝ} (hA : 0<A) (hB : 0<B)
    (h : regAt μ A t) : regAt μ B t := by
  rcases h with ⟨ht,C,hC,H⟩
  let d := min A B/2
  have hd : 0<d := by dsimp [d]; positivity
  have hdA : d<A := by dsimp [d]; linarith [min_le_left A B]
  have hdB : d<B := by dsimp [d]; linarith [min_le_right A B]
  let K := B/d
  have hK : 1≤K := (one_le_div hd).mpr hdB.le
  have hKt : 1≤K^t := Real.one_le_rpow hK ht
  refine ⟨ht,C*K^t,by nlinarith,?_⟩
  intro x r R hr hrr hR
  have hR0 := hr.trans hrr
  have hratio0 : 0≤r/R := div_nonneg hr.le hR0.le
  have hpow0 : 0≤(r/R)^t := Real.rpow_nonneg hratio0 _
  have hcoeff : 0≤C*K^t*(r/R)^t := by positivity
  by_cases hRd : R≤d
  · have H' := H x r R hr hrr (hRd.trans_lt hdA)
    have hle : C*(r/R)^t≤C*K^t*(r/R)^t := by
      nlinarith [mul_nonneg (show 0≤C*(K^t-1) by positivity [show 0≤K^t-1 by linarith]) hpow0]
    exact H'.trans (mul_le_mul_of_nonneg_right hle measureReal_nonneg)
  · have hRd' : d<R := lt_of_not_ge hRd
    by_cases hrd : r<d
    · have H' := H x r d hr hrd hdA
      have hratio : r/d≤K*(r/R) := by
        dsimp [K]
        have H1 : r/R * R = r := by field_simp
        have H2 : (B/d)*(r/R)*d=B*(r/R) := by field_simp
        apply (div_le_iff₀ hd).mpr
        rw [H2]
        nlinarith
      have hp := Real.rpow_le_rpow (div_nonneg hr.le hd.le) hratio ht
      rw [Real.mul_rpow (by linarith) hratio0] at hp
      have hle : C*(r/d)^t≤C*K^t*(r/R)^t := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hp (by linarith)
      exact H'.trans ((mul_le_mul_of_nonneg_right hle measureReal_nonneg).trans
        (mul_le_mul_of_nonneg_left (measureReal_mono (Metric.closedBall_subset_closedBall hRd'.le)) hcoeff))
    · have hratio : 1≤K*(r/R) := by
        dsimp [K]
        have H1 : r/R*R=r := by field_simp
        have H2 : (B/d)*(r/R)*d=B*(r/R) := by field_simp
        -- use 1≤B/d*(r/R) by multiplying the two positive denominators.
        have H3 : d≤B*(r/R) := by nlinarith
        have H4 : d≤(B/d)*(r/R)*d := H2 ▸ H3
        nlinarith
      have hp := Real.one_le_rpow hratio ht
      rw [Real.mul_rpow (by linarith) hratio0] at hp
      have hcoeff' : 1≤C*K^t*(r/R)^t := by nlinarith
      calc
        _ ≤ μ.real (Metric.closedBall x R) := measureReal_mono (Metric.closedBall_subset_closedBall hrr.le)
        _ = 1*μ.real (Metric.closedBall x R) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff' measureReal_nonneg

theorem F_reg_cutoff (μ : Measure F) [IsFiniteMeasure μ] {R₀ t : ℝ} (hR₀ : 0<R₀) :
    regAt μ R₀ t ↔ regExp μ t := by
  have hdiam : 0<Metric.diam F := (by norm_num : 0<(2/5:ℝ)).trans_le F_diam_lower
  exact ⟨fun h => regAt_change μ hR₀ hdiam h,fun h => regAt_change μ hdiam hR₀ h⟩

theorem Ray_reg_cutoff (μ : Measure Ray) [IsFiniteMeasure μ] {R₀ t : ℝ} (hR₀ : 0<R₀) :
    regAt μ R₀ t ↔ rayRegExp μ t :=
  ⟨fun h => regAt_change μ hR₀ (by norm_num : 0<(1:ℝ)) h,
   fun h => regAt_change μ (by norm_num : 0<(1:ℝ)) hR₀ h⟩

theorem finite_positive_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (hs : ∀ x : X, ∀ r>0, 0<μ.real (Metric.ball x r)) (x : X) {R : ℝ} (hR : 0<R) :
    0<μ.real (Metric.closedBall x R) :=
  (hs x R hR).trans_le (measureReal_mono Metric.ball_subset_closedBall)

/-- Divided and cross-multiplied regularity inequalities are exactly equivalent. -/
theorem regAt_ratio_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (hs : ∀ x : X, ∀ r>0, 0<μ.real (Metric.ball x r)) (R₀ t : ℝ) :
    regAt μ R₀ t ↔
      0≤t ∧ ∃ C≥1, ∀ (x : X) (r R : ℝ), 0<r → r<R → R<R₀ →
        μ.real (Metric.closedBall x r)/μ.real (Metric.closedBall x R)≤C*(r/R)^t := by
  constructor <;> rintro ⟨ht,C,hC,H⟩ <;> refine ⟨ht,C,hC,?_⟩
  · intro x r R hr hrr hR
    exact (div_le_iff₀ (finite_positive_ball μ hs x (hr.trans hrr))).mpr (H x r R hr hrr hR)
  · intro x r R hr hrr hR
    exact (div_le_iff₀ (finite_positive_ball μ hs x (hr.trans hrr))).mp (H x r R hr hrr hR)

#print axioms regAt_change
#print axioms F_reg_cutoff
#print axioms Ray_reg_cutoff
#print axioms regAt_ratio_iff
end
end LowerAssouad

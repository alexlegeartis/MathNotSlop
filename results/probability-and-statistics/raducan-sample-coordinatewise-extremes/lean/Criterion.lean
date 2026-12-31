import Moments
namespace RRRZ
noncomputable section
open MeasureTheory Set Filter
variable {α : Type*} [MeasurableSpace α] (R : Rank α) (μ : Measure α) [IsProbabilityMeasure μ]

def PositiveLower (a : ℕ → ℝ) : Prop := ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N, ε ≤ a n
def PositiveSmall (M : ℝ → ℝ) : Prop := ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0<t → t≤η → ε ≤ M t
def H (t : ℝ) := μ.real {x | R.r x ≤ t}
lemma Hmeas (t : ℝ) : MeasurableSet {x | R.r x ≤ t} := measurableSet_le R.meas measurable_const
lemma H_nonneg (t : ℝ) : 0 ≤ H R μ t := ENNReal.toReal_nonneg
lemma H_indicator (t : ℝ) : ∫ x, ({x | R.r x ≤ t} : Set α).indicator (fun _ => (1:ℝ)) x ∂μ = H R μ t := by
  rw [integral_indicator_const 1 (Hmeas R t), H, smul_eq_mul, mul_one]
lemma indicator_int (t : ℝ) (c : ℝ) :
    Integrable (({x | R.r x ≤ t} : Set α).indicator (fun _ => c)) μ :=
  (integrable_const c).indicator (Hmeas R t)

lemma moment_upper (n : ℕ) (t : ℝ) :
    moment R μ n ≤ (n:ℝ)*H R μ t + Mt R μ n t := by
  have I := integral_mono (wint R μ n) ((indicator_int R μ t 1).add (tailint R μ n t))
    (fun x => by
      by_cases h : R.r x ≤ t
      · simp [Set.indicator_of_mem, h, tail, not_lt.mpr h]
        exact w_le_one _ (R.nonneg x) (R.leone x)
      · simp [Set.indicator_of_notMem, h, tail, lt_of_not_ge h])
  change (∫ x, w n (R.r x) ∂μ) ≤ ∫ x, ({x | R.r x ≤ t} : Set α).indicator (fun _ => (1:ℝ)) x + tail n t (R.r x) ∂μ at I
  rw [integral_add (indicator_int R μ t 1) (tailint R μ n t), H_indicator R μ t] at I
  unfold moment Mt
  nlinarith [mul_le_mul_of_nonneg_left I (Nat.cast_nonneg n)]
lemma moment_lower (n : ℕ) {t : ℝ} (ht : t ≤ 1) :
    (n:ℝ)*w n t*H R μ t ≤ moment R μ n := by
  have I := integral_mono (indicator_int R μ t (w n t)) (wint R μ n) (fun x => by
    by_cases h : R.r x ≤ t
    · simp [Set.indicator_of_mem, h, w]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    · simp [Set.indicator_of_notMem, h]
      exact w_nonneg _ (R.leone x))
  rw [integral_indicator_const _ (Hmeas R t), smul_eq_mul] at I
  unfold moment H
  nlinarith [mul_le_mul_of_nonneg_left I (Nat.cast_nonneg n)]

lemma positive_from_H (h : PositiveSmall (fun t => H R μ t/t)) :
    PositiveLower (moment R μ) := by
  obtain ⟨ε,hε,η,hη,h⟩ := h
  refine ⟨ε/4,by positivity,⌈(1/η:ℝ)⌉₊+2,?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < (n:ℝ) := by positivity
  let t := 1/(2*(n:ℝ))
  have ht0 : 0 < t := by dsimp [t]; positivity
  have htη : t ≤ η := by
    apply (div_le_iff₀ (show 0<2*(n:ℝ) by positivity)).2
    have H := Nat.le_ceil (1/η:ℝ)
    have Hn : (⌈(1/η:ℝ)⌉₊:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show ⌈(1/η:ℝ)⌉₊ ≤ n by omega)
    have HH : 1 ≤ (n:ℝ)*η := (div_le_iff₀ hη).1 (H.trans Hn)
    nlinarith
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have ht1 : t ≤ 1 := by dsimp [t]; apply (div_le_iff₀ (by positivity)).2; linarith
  have hH := (le_div_iff₀ ht0).1 (h t ht0 htη)
  have HB := one_add_mul_sub_le_pow (a:=1-t) (by linarith) (n-1)
  have hc : ((n-1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hnt : (n:ℝ)*t = 1/2 := by dsimp [t]; field_simp <;> ring
  have hw : (1/2:ℝ) ≤ w n t := by
    unfold w
    nlinarith [mul_le_mul_of_nonneg_right hc ht0.le]
  have low := moment_lower R μ n ht1
  calc
    ε/4 = (n:ℝ)*(1/2)*(ε*t) := by nlinarith
    _ ≤ (n:ℝ)*w n t*H R μ t := by
      gcongr
    _ ≤ _ := low

lemma H_from_positive (hm : MomentBound R μ) (h : PositiveLower (moment R μ)) :
    PositiveSmall (fun t => H R μ t/t) := by
  obtain ⟨ε,hε,N,h⟩ := h
  let C : ℝ := max (N:ℝ) (max 2 (12/ε))
  have hCN : (N:ℝ) ≤ C := le_max_left _ _
  have hC2 : 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCε : 12/ε ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 < C := by linarith
  have hCε' : 12 ≤ C*ε := (div_le_iff₀ hε).1 hCε
  refine ⟨ε/(2*(C+1)),by positivity,1,by norm_num,?_⟩
  intro t ht ht1
  let n := ⌈C/t⌉₊
  have hceil : C/t ≤ (n:ℝ) := Nat.le_ceil _
  have hn_upper : (n:ℝ) ≤ C/t+1 := (Nat.ceil_lt_add_one (div_nonneg hC.le ht.le)).le
  have hnt : C ≤ (n:ℝ)*t := (div_le_iff₀ ht).1 hceil
  have hntupper : (n:ℝ)*t ≤ C+1 := by
    have := (le_div_iff₀ ht).mp (show (n:ℝ) ≤ (C+t)/t by rwa [add_div,div_self ht.ne'] )
    linarith
  have hn0 : 2 ≤ n := by
    have H : (2:ℝ) ≤ (n:ℝ) := by nlinarith [mul_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) (sub_nonneg.mpr ht1)]
    exact_mod_cast H
  have hnN : N ≤ n := by
    have H : (N:ℝ) ≤ (n:ℝ) := by nlinarith [mul_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) (sub_nonneg.mpr ht1)]
    exact_mod_cast H
  have Htail := Mt_bound R μ hm hn0 ht.le
  have e1 : Real.exp (-(n:ℝ)*t/2) ≤ Real.exp (-C/2) := Real.exp_le_exp.mpr (by linarith)
  have e2 : Real.exp (-C/2) ≤ ε/6 := by
    rw [show -C/2 = -(C/2) by ring, Real.exp_neg]
    have Hp := Real.add_one_le_exp (C/2)
    have He : 6 ≤ Real.exp (C/2)*ε := by nlinarith [mul_le_mul_of_nonneg_right Hp hε.le]
    rw [← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    linarith [mul_comm (ε/6) (Real.exp (C/2))]
  have hh := h n hnN
  have hu := moment_upper R μ n t
  have hH : ε/2 ≤ (n:ℝ)*H R μ t := by linarith
  have hTH : ε/2*t ≤ (C+1)*H R μ t := by
    have h1 := mul_le_mul_of_nonneg_right hH ht.le
    have h2 := mul_le_mul_of_nonneg_right hntupper (H_nonneg R μ t)
    nlinarith
  apply (le_div_iff₀ ht).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0 < 2*(C+1) by positivity)).2
  nlinarith

theorem rank_criterion (hm : MomentBound R μ) :
    PositiveLower (moment R μ) ↔ PositiveSmall (fun t => H R μ t/t) :=
  ⟨H_from_positive R μ hm,positive_from_H R μ⟩
end
end RRRZ
#print axioms RRRZ.rank_criterion

import ABT.Tape
import ABT.Exchange

/-! The actual discrete output, in consecutive pairs of cycle lengths. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

abbrev Cycles := ℕ → ℕ × ℕ

def drops (m : ℕ) (z : ℕ × ℕ) : ℕ × ℕ := (m-z.1, z.1-z.2)

def cycles (b : Bool) (m : ℕ) (e : ℝ) (w : Ω) : Cycles
  | 0 => drops m (mid b m e (w 0), last m (w 0))
  | i+1 => cycles b (last m (w 0)) (finish m e (w 0)) (tl w) i

lemma meas_cycles (b : Bool) (m : ℕ) (e : ℝ) : Measurable (cycles b m e) := by
  suffices ∀ i, Measurable (fun z : ℕ × ℝ × Ω ↦ cycles b z.1 z.2.1 z.2.2 i) from
    measurable_pi_lambda _ fun i ↦ (this i).comp
      (show Measurable (fun w : Ω ↦ (m,e,w)) by fun_prop)
  intro i
  induction i with
  | zero => simp only [cycles, drops]; fun_prop
  | succ i ih =>
    exact ih.comp (show Measurable (fun z : ℕ × ℝ × Ω ↦
      (last z.1 (z.2.2 0),finish z.1 z.2.1 (z.2.2 0),tl z.2.2)) by fun_prop)

lemma cycles_push (b : Bool) (m : ℕ) (e : ℝ) (p : Box) (w : Ω) :
    cycles b m e (push p w) =
      push (drops m (mid b m e p, last m p)) (cycles b (last m p) (finish m e p) w) := by
  ext i <;> cases i <;> rfl

lemma cycles_zero (b : Bool) (e : ℝ) (w : Ω) : cycles b 0 e w = fun _ ↦ (0,0) := by
  funext i
  induction i generalizing e w with
  | zero =>
    have h := (mid_bounds b 0 e (w 0)).2
    simp [cycles,drops, Nat.eq_zero_of_le_zero h]
  | succ i ih => simp only [cycles,last,k₀,step_zero]; exact ih _ _

lemma cycles_natural (m : ℕ) (e : ℝ) (w : Ω) : cycles false m e w = cycles false m 0 w := by
  funext i
  induction i generalizing m e w with
  | zero => simp [cycles]
  | succ i ih =>
    simp only [cycles]
    exact (ih _ _ _).trans (ih _ _ _).symm

lemma bound_one {α : Type*} [MeasureSpace α] [IsProbabilityMeasure (volume : Measure α)]
    {f : α → ℝ} (hf : ∀ a, |f a| ≤ 1) : |∫ x, f x| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := (volume : Measure α)) (f := f)
    (C := 1) (ae_of_all _ fun x ↦ by simpa using hf x)

lemma cycles_test (m : ℕ) (e : ℝ) {f : Cycles → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) :
    (∫ w, f (cycles true m e w)) = ∫ w, f (cycles false m 0 w) := by
  induction m using Nat.strong_induction_on generalizing e f with
  | h m ih =>
    by_cases hm : m = 0
    · simp [hm, cycles_zero]
    have hpos := Nat.pos_of_ne_zero hm
    let g := fun z : ℕ × ℕ ↦ ∫ w, f (push (drops m z) (cycles false z.2 0 w))
    have bg : ∀ z, |g z| ≤ 1 := fun z ↦ bound_one (fun w ↦ hb _)
    change (∫ w, (f ∘ cycles true m e) w) = ∫ w, (f ∘ cycles false m 0) w
    rw [fold_tape (abs_int (hf.comp (meas_cycles true m e)) (fun _ ↦ hb _)),
      fold_tape (abs_int (hf.comp (meas_cycles false m 0)) (fun _ ↦ hb _))]
    simp only [Function.comp_apply, cycles_push, mid_false]
    apply Eq.trans _ ((pair_law m e bg).trans _)
    · apply integral_congr_ae
      refine ae_of_all _ fun p ↦ ?_
      let F := fun y ↦ f (push (drops m (mid true m e p, last m p)) y)
      exact ih _ (last_lt hpos p) (finish m e p) (f := F)
        (hf.comp (meas_push measurable_const measurable_id)) (fun y ↦ hb _)
    · apply integral_congr_ae
      refine ae_of_all _ fun p ↦ ?_
      dsimp [g]
      simp_rw [cycles_natural (last m p) (finish m 0 p)]

/-- Equality as measures on infinite sequences. The reference is precisely ABT (5.2)–(5.3). -/
theorem discrete_marginal (m : ℕ) (e : ℝ) :
    volume.map (cycles true m e) = volume.map (cycles false m 0) := by
  ext s hs
  rw [Measure.map_apply (meas_cycles ..) hs, Measure.map_apply (meas_cycles ..) hs]
  have h := cycles_test m e (f := s.indicator (fun _ ↦ (1:ℝ)))
    (measurable_const.indicator hs) (fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])
  change (∫ w, (cycles true m e ⁻¹' s).indicator (fun _ ↦ (1:ℝ)) w) =
    ∫ w, (cycles false m 0 ⁻¹' s).indicator (fun _ ↦ (1:ℝ)) w at h
  rw [integral_indicator ((meas_cycles true m e) hs),
    integral_indicator ((meas_cycles false m 0) hs), setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

end ABT

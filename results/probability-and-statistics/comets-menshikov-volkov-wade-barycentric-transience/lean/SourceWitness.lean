import Conclusion
open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped ENNReal
namespace CMVW
noncomputable section
lemma increment_eq (ω : Ω) (n : ℕ) : X ω (n+1)-X ω n=delta ω n := by
  rw [X_succ,add_sub_cancel_left]
lemma hist_bounded (n : ℕ) :
    μ[(fun ω=>({d : ℝ | |d|≤1}:Set ℝ).indicator (1:ℝ→ℝ) (delta ω n))|history n] =ᵐ[μ] fun _=> (1:ℝ) := by
  have E : (fun ω=>({d : ℝ | |d|≤1}:Set ℝ).indicator (1:ℝ→ℝ) (delta ω n)) = fun _ : Ω=>(1:ℝ) := by
    funext ω
    have H : delta ω n ∈ ({d : ℝ | |d|≤1}:Set ℝ) := (delta_abs ω n).le
    rw [Set.indicator_of_mem H] <;> rfl
  rw [E,condExp_const (history.le n)]
lemma hist_far (n : ℕ) : ∀ᵐ ω ∂μ, 200 < |X ω n-G ω n| →
    (μ[(fun ω=>delta ω n)|history n]) ω = (-1/2)*(X ω n-G ω n)/|X ω n-G ω n| := by
  filter_upwards [hist_drift n] with ω h
  rw [←Y_eq]
  intro hy
  exact h.trans (drift_far _ hy)
lemma hist_elliptic (n : ℕ) (d : ℝ) (hd : |d|=1) :
    ∀ᵐ ω ∂μ, 1/4≤
      (μ[(fun ω=>({z : ℝ | d*z≥1/4}:Set ℝ).indicator (1:ℝ→ℝ) (delta ω n))|history n]) ω := by
  have hm : MeasurableSet ({z : ℝ | d*z≥1/4}:Set ℝ) :=
    measurableSet_le measurable_const (measurable_const.mul measurable_id)
  filter_upwards [hist_law n _ hm] with ω h
  change (1:ℝ)/4 ≤ (μ[(fun w=>({z : ℝ | d*z≥1/4}:Set ℝ).indicator (fun _=>(1:ℝ)) (delta w n))|history n]) ω
  rw [h]
  exact elliptic _ _ _ hd
lemma hist_uniform_elliptic (n : ℕ) :
    ∀ᵐ ω ∂μ, ∀ d : ℝ, |d|=1 → 1/4≤
      (μ[(fun ω=>({z : ℝ | d*z≥1/4}:Set ℝ).indicator (1:ℝ→ℝ) (delta ω n))|history n]) ω := by
  filter_upwards [hist_elliptic n 1 (by norm_num),hist_elliptic n (-1) (by norm_num)] with ω hp hm
  intro d hd
  rcases eq_or_eq_neg_of_abs_eq (show |d|=|(1:ℝ)| by simpa using hd) with h|h
  · subst d; simpa only [abs_one] using hp
  · subst d; simpa only [abs_one] using hm
/-- The assumptions of both preprint versions, specialized to this actual process
in dimension one, B=1, epsilon0=1/4, beta=0, rho=-1/2, sigma^2=1.
The drift remainder is zero outside a fixed interval; the off-diagonal condition is vacuous. -/
structure SourceHypotheses : Prop where
  probability : IsProbabilityMeasure μ
  start : ∀ ω, X ω 0=0
  adapted : ∀ n : ℕ, Measurable[history n] (fun ω=>X ω n)
  centre : ∀ ω n, G ω n=(∑ i∈range (n+1),X ω i)/((n:ℝ)+1)
  increment : ∀ ω n, X ω (n+1)-X ω n=delta ω n
  lattice : ∀ ω n, ∃ z : ℤ, X ω n=z
  nearest : ∀ ω n, |delta ω n|=1
  kernel_probability : ∀ x g, IsProbabilityMeasure (transition x g)
  kernel_measurable : ∀ A : Set ℝ, MeasurableSet A →
    Measurable (fun p : ℝ × ℝ=>(transition p.1 p.2).real A)
  kernel_law : ∀ n (A : Set ℝ), MeasurableSet A →
    μ[(fun ω=>A.indicator (1:ℝ→ℝ) (X ω (n+1)))|history n] =ᵐ[μ]
      fun ω=>(transition (X ω n) (G ω n)).real A
  bounded : ∀ n, μ[(fun ω=>({d : ℝ | |d|≤1}:Set ℝ).indicator (1:ℝ→ℝ) (delta ω n))|history n] =ᵐ[μ] fun _=> (1:ℝ)
  drift : ∀ n, ∀ᵐ ω ∂μ, 200 < |X ω n-G ω n| →
    (μ[(fun ω=>delta ω n)|history n]) ω = (-1/2)*(X ω n-G ω n)/|X ω n-G ω n|
  ellipticity : ∀ n, ∀ᵐ ω ∂μ, ∀ d : ℝ, |d|=1 → 1/4≤
    (μ[(fun ω=>({z : ℝ | d*z≥1/4}:Set ℝ).indicator (1:ℝ→ℝ) (delta ω n))|history n]) ω
  second : ∀ n, μ[(fun ω=>delta ω n^2)|history n] =ᵐ[μ] fun _=>(1:ℝ)
lemma source_hypotheses : SourceHypotheses :=
  ⟨inferInstance,X_zero,fun n=>history_X le_rfl,G_mean,increment_eq,X_integral,delta_abs,
    transition_prob,transition_meas,hist_position,hist_bounded,hist_far,hist_uniform_elliptic,hist_second⟩
theorem source_counterexample :
    SourceHypotheses ∧
    (∀ᵐ ω ∂μ,
      liminf (fun n=>ENNReal.ofReal |X ω n-G ω n|) atTop < ∞ ∧
      (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, 70*log ((n:ℝ)+1)-C≤X ω n) ∧
      Tendsto (fun n=>|X ω n|) atTop atTop) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n=>|X ω n|) atTop atTop) ∧
    ¬ (∀ᵐ ω ∂μ, Tendsto (fun n=>|X ω n-G ω n|) atTop atTop) :=
  ⟨source_hypotheses,full_conclusion,refutes_biconditional⟩
end
end CMVW

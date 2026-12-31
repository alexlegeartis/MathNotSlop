import Game

namespace MS
open Set Filter
open scoped Topology BigOperators
noncomputable section

theorem mix_smul (p q c a b f g : ℝ) :
    mix p q (c*a) (c*b) (c*f) (c*g) = c*mix p q a b f g := by
  unfold mix avg
  ring

theorem run_inside (P : Param) (s : Bool) (opp : Policy) (n : ℕ) (h : History) (x : ℝ)
    (f : ℝ→ℝ) (hx : Interior P x) :
    run P s opp (n+1) h x f =
      mix ((policies P s opp).1 h x).val ((policies P s opp).2 h x).val
        (run P s opp n ((true,true)::h) (x+1) f)
        (run P s opp n ((true,false)::h) (x-P.d) f)
        (run P s opp n ((false,true)::h) (x-P.a) f)
        (run P s opp n ((false,false)::h) (x+1) f) :=
  expected_inside P _ _ n h x f hx

theorem run_outside (P : Param) (s : Bool) (opp : Policy) (n : ℕ) (h : History) (x : ℝ)
    (f : ℝ→ℝ) (hx : ¬ Interior P x) :
    run P s opp n h x f=f x :=
  expected_outside P _ _ n h x hx f

theorem run_one (P : Param) (s : Bool) (opp : Policy) (h : History) (x : ℝ) (f : ℝ→ℝ) :
    run P s opp 1 h x f=E P s (opp h x).val f x := by
  by_cases hx : Interior P x
  · rw [run_inside P s opp 0 h x f hx]
    cases s
    · change _=evalStep P (opp h x).val (localP P false x) f x
      rw [evalStep,if_pos hx]
      rfl
    · change _=evalStep P (localP P true x) (opp h x).val f x
      rw [evalStep,if_pos hx]
      rfl
  · rw [run_outside P s opp _ h x f hx,E_outside _ _ _ _ _ hx]

/-- Summation of the exact one-step potential drift, against arbitrary
history-dependent opponents with the same conditional bound at every history. -/
theorem run_drift {P : Param} {γ : ℝ} (hγ : 0<γ) (hgap : GapWitness P γ)
    (s : Bool) (opp : Policy) (n : ℕ) (h : History) (x : ℝ) :
    run P s opp (n+1) h x (U P s) ≤
      run P s opp n h x (U P s) - γ^2*run P s opp n h x (active P) := by
  induction n generalizing h x with
  | zero =>
    rw [run_one]
    exact E_drift hγ hgap s (opp h x).val (opp h x).property x
  | succ n ih =>
    by_cases hx : Interior P x
    · rw [run_inside P s opp (n+1) h x _ hx,run_inside P s opp n h x (U P s) hx,
        run_inside P s opp n h x (active P) hx]
      have hmono := mix_mono ((policies P s opp).1 h x).property.1
        ((policies P s opp).1 h x).property.2 ((policies P s opp).2 h x).property.1
        ((policies P s opp).2 h x).property.2
        (ih ((true,true)::h) (x+1)) (ih ((true,false)::h) (x-P.d))
        (ih ((false,true)::h) (x-P.a)) (ih ((false,false)::h) (x+1))
      rw [mix_sub,mix_smul] at hmono
      exact hmono
    · rw [run_outside P s opp _ h x (U P s) hx,
        run_outside P s opp _ h x (U P s) hx,
        run_outside P s opp _ h x (active P) hx,active,if_neg hx,mul_zero,sub_zero]

/-- Expected truncated duration equals the sum of its finite-horizon
survival probabilities (the indicator of being active at time k). -/
def duration (P : Param) (s : Bool) (opp : Policy) (n : ℕ) (h : History) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, run P s opp k h x (active P)

theorem duration_potential {P : Param} {γ : ℝ} (hγ : 0<γ) (hgap : GapWitness P γ)
    (s : Bool) (opp : Policy) (n : ℕ) (h : History) (x : ℝ) :
    γ^2*duration P s opp n h x ≤ U P s x-run P s opp n h x (U P s) := by
  induction n with
  | zero => simp [duration,run,expected]
  | succ n ih =>
    change γ^2*(∑ k ∈ Finset.range (n+1), run P s opp k h x (active P))≤_
    rw [Finset.sum_range_succ,mul_add]
    change γ^2*duration P s opp n h x + _ ≤ _
    have hd := run_drift hγ hgap s opp n h x
    linarith

theorem run_U_nonneg (P : Param) (s : Bool) (opp : Policy) (n : ℕ) (h : History) (x : ℝ) :
    0≤run P s opp n h x (U P s) := by
  unfold run
  have hh := expected_mono P (policies P s opp).1 (policies P s opp).2 n (fun _=>0) (U P s) (fun y=>(U_bounds P s y).1) h x
  rwa [expected_const] at hh

theorem duration_bound {P : Param} {γ : ℝ} (hγ : 0<γ) (hgap : GapWitness P γ)
    (s : Bool) (opp : Policy) (n : ℕ) (h : History) (x : ℝ) :
    γ^2*duration P s opp n h x ≤ active P x := by
  by_cases hx : Interior P x
  · rw [active,if_pos hx]
    linarith [duration_potential hγ hgap s opp n h x,run_U_nonneg P s opp n h x,(U_bounds P s x).2]
  · have hh : duration P s opp n h x=0 := by
      unfold duration
      apply Finset.sum_eq_zero
      intro k _
      rw [run_outside P s opp k h x _ hx,active,if_neg hx]
    rw [hh,mul_zero,active,if_neg hx]

theorem total_duration_bound {P : Param} {γ : ℝ} (hγ : 0<γ) (hgap : GapWitness P γ)
    (s : Bool) (opp : Policy) (h : History) (x : ℝ) :
    (⨆ n, duration P s opp n h x) ≤ active P x / γ^2 := by
  apply ciSup_le
  intro n
  exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact duration_bound hγ hgap s opp n h x)

end
end MS

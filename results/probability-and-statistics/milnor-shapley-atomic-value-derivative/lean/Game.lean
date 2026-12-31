import Finite

namespace MS
open Set Filter
open scoped Topology
noncomputable section

/-- The upper terminal approximation pays one on still-active paths. -/
def upperBase (P : Param) (x : ℝ) : ℝ := base P x + active P x

theorem upperBase_le_one (P : Param) (x : ℝ) : upperBase P x≤1 := by
  by_cases hx : Interior P x
  · simp [upperBase,base,active,hx,not_le_of_gt hx.2]
  · simp [upperBase,active,hx,(base_profile P).le_one x]

theorem base_le_upper (P : Param) (x : ℝ) : base P x≤upperBase P x := by
  unfold upperBase
  linarith [active_nonneg P x]

theorem base_le_value (P : Param) (x : ℝ) : base P x≤w P x := v_le_w P 0 x

theorem value_le_upper (P : Param) (x : ℝ) : w P x≤upperBase P x := by
  by_cases hx : Interior P x
  · simpa [upperBase,base,active,hx,not_le_of_gt hx.2] using (w_profile P).le_one x
  · rw [profile_base_outside (w_profile P) hx]
    exact base_le_upper P x

theorem expected_inside (P : Param) (p q : Policy) (n : ℕ) (h : History) (x : ℝ)
    (f : ℝ→ℝ) (hx : Interior P x) : expected P p q (n+1) h x f =
      mix (p h x).val (q h x).val
        (expected P p q n ((true,true)::h) (x+1) f)
        (expected P p q n ((true,false)::h) (x-P.d) f)
        (expected P p q n ((false,true)::h) (x-P.a) f)
        (expected P p q n ((false,false)::h) (x+1) f) := by rw [expected,if_pos hx]

theorem expected_base_mono (P : Param) (p q : Policy) (n : ℕ) (h : History) (x : ℝ) :
    expected P p q n h x (base P) ≤ expected P p q (n+1) h x (base P) := by
  induction n generalizing h x with
  | zero =>
    change base P x ≤ _
    by_cases hx : Interior P x
    · rw [show base P x=0 by simp [base,not_le_of_gt hx.2]]
      have hh := expected_mono P p q 1 (fun _=>0) (base P) (base_profile P).nonneg h x
      rwa [expected_const] at hh
    · rw [expected_outside _ _ _ _ _ _ hx]
  | succ n ih =>
    by_cases hx : Interior P x
    · rw [expected_inside P p q n h x _ hx,expected_inside P p q (n+1) h x _ hx]
      exact mix_mono (p h x).property.1 (p h x).property.2 (q h x).property.1 (q h x).property.2
        (ih _ _) (ih _ _) (ih _ _) (ih _ _)
    · rw [expected_outside P p q (n+1) h x hx,expected_outside P p q (n+2) h x hx]

theorem expected_upper_anti (P : Param) (p q : Policy) (n : ℕ) (h : History) (x : ℝ) :
    expected P p q (n+1) h x (upperBase P) ≤ expected P p q n h x (upperBase P) := by
  induction n generalizing h x with
  | zero =>
    change _ ≤ upperBase P x
    by_cases hx : Interior P x
    · rw [show upperBase P x=1 by simp [upperBase,base,active,hx,not_le_of_gt hx.2]]
      have hh := expected_mono P p q 1 (upperBase P) (fun _=>1) (upperBase_le_one P) h x
      rwa [expected_const] at hh
    · rw [expected_outside _ _ _ _ _ _ hx]
  | succ n ih =>
    by_cases hx : Interior P x
    · rw [expected_inside P p q (n+1) h x _ hx,expected_inside P p q n h x _ hx]
      exact mix_mono (p h x).property.1 (p h x).property.2 (q h x).property.1 (q h x).property.2
        (ih _ _) (ih _ _) (ih _ _) (ih _ _)
    · rw [expected_outside P p q (n+2) h x hx,expected_outside P p q (n+1) h x hx]

theorem expected_base_le_upper (P : Param) (p q : Policy) (n m : ℕ) (h : History) (x : ℝ) :
    expected P p q n h x (base P) ≤ expected P p q m h x (upperBase P) := by
  have hm : Monotone (fun k => expected P p q k h x (base P)) := monotone_nat_of_le_succ (fun k => expected_base_mono P p q k h x)
  have ha : Antitone (fun k => expected P p q k h x (upperBase P)) := antitone_nat_of_succ_le (fun k => expected_upper_anti P p q k h x)
  rcases le_total n m with hnm|hmn
  · exact (hm hnm).trans (expected_mono P p q m _ _ (base_le_upper P) h x)
  · exact (expected_mono P p q n _ _ (base_le_upper P) h x).trans (ha hmn)

/-- Every ordinary bounded payoff for never-absorbed plays, with payoff zero
at the lower terminal and one at the upper terminal, has these finite-tree
expectation brackets. No assumption on nontermination is made here. -/
def Compatible (P : Param) (x : ℝ) (pay : Policy → Policy → ℝ) : Prop :=
  ∀ p q n, expected P p q n [] x (base P)≤pay p q ∧
    pay p q≤expected P p q n [] x (upperBase P)

/-- The payoff that pays one exactly for eventual upper absorption. -/
def lowerPayoff (P : Param) (x : ℝ) (p q : Policy) : ℝ :=
  ⨆ n, expected P p q n [] x (base P)

theorem lowerPayoff_compatible (P : Param) (x : ℝ) : Compatible P x (lowerPayoff P x) := by
  intro p q n
  have hb : BddAbove (range (fun k => expected P p q k [] x (base P))) :=
    ⟨expected P p q 0 [] x (upperBase P), by
      rintro _ ⟨k,rfl⟩; exact expected_base_le_upper P p q k 0 [] x⟩
  exact ⟨le_ciSup hb n,ciSup_le (fun k => expected_base_le_upper P p q k n [] x)⟩

/-- The lower finite-payoff error is at most the actual survival probability. -/
theorem run_base_error (P : Param) (s : Bool) (opp : Policy) (n : ℕ) (h : History) (x : ℝ) :
    0≤w P x-run P s opp n h x (base P) ∧
    w P x-run P s opp n h x (base P)≤run P s opp n h x (active P) := by
  have hw := run_w P s opp n h x
  unfold run at hw ⊢
  have h1 := expected_mono P (policies P s opp).1 (policies P s opp).2 n _ _ (base_le_value P) h x
  have h2 := expected_mono P (policies P s opp).1 (policies P s opp).2 n
    (fun y=>w P y-base P y) (active P)
    (fun y=>by have hh:=value_le_upper P y; unfold upperBase at hh; linarith) h x
  rw [expected_sub,hw] at h2
  rw [hw] at h1
  exact ⟨sub_nonneg.mpr h1,h2⟩

theorem run_upper_error (P : Param) (s : Bool) (opp : Policy) (n : ℕ) (h : History) (x : ℝ) :
    0≤run P s opp n h x (upperBase P)-w P x ∧
    run P s opp n h x (upperBase P)-w P x≤run P s opp n h x (active P) := by
  have hw := run_w P s opp n h x
  unfold run at hw ⊢
  have h1 := expected_mono P (policies P s opp).1 (policies P s opp).2 n _ _ (value_le_upper P) h x
  have h2 := expected_mono P (policies P s opp).1 (policies P s opp).2 n
    (fun y=>upperBase P y-w P y) (active P)
    (fun y=>by have hh:=base_le_value P y; unfold upperBase; linarith) h x
  rw [expected_sub,hw] at h2
  rw [hw] at h1
  exact ⟨sub_nonneg.mpr h1,h2⟩

theorem run_base_tendsto_value (P : Param) (s : Bool) (opp : Policy) (h : History) (x : ℝ) :
    Tendsto (fun n => run P s opp n h x (base P)) atTop (𝓝 (w P x)) := by
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (run_survival_tendsto_zero P s opp h x)
    (fun n => (run_base_error P s opp n h x).1) (fun n => (run_base_error P s opp n h x).2)
  have hv := (tendsto_const_nhds : Tendsto (fun _ : ℕ => w P x) atTop (𝓝 (w P x))).sub ht
  simpa only [sub_zero,sub_sub_cancel] using hv

theorem run_upper_tendsto_value (P : Param) (s : Bool) (opp : Policy) (h : History) (x : ℝ) :
    Tendsto (fun n => run P s opp n h x (upperBase P)) atTop (𝓝 (w P x)) := by
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (run_survival_tendsto_zero P s opp h x)
    (fun n => (run_upper_error P s opp n h x).1) (fun n => (run_upper_error P s opp n h x).2)
  have hv := ht.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => w P x) atTop (𝓝 (w P x)))
  simpa only [zero_add,sub_add_cancel] using hv

/-- The two stationary saddle strategies achieve the same value against
arbitrary history-dependent policies, for every bounded nontermination payoff. -/
theorem infinite_value (P : Param) (x : ℝ) (pay : Policy → Policy → ℝ)
    (hpay : Compatible P x pay) : IsValue pay (w P x) := by
  refine ⟨localPolicy P true,localPolicy P false,?_,?_⟩
  · intro q
    apply le_of_tendsto (run_base_tendsto_value P true q [] x)
    apply Eventually.of_forall
    intro n
    exact (hpay (localPolicy P true) q n).1
  · intro p
    apply ge_of_tendsto (run_upper_tendsto_value P false p [] x)
    apply Eventually.of_forall
    intro n
    exact (hpay p (localPolicy P false) n).2

theorem actual_value (P : Param) (x : ℝ) : IsValue (lowerPayoff P x) (w P x) :=
    infinite_value P x _ (lowerPayoff_compatible P x)

end
end MS

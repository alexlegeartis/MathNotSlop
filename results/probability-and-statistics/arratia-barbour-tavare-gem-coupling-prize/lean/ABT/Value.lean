import ABT.Tape
import ABT.Potential

/-! Summability and a recursion for both the cost and the number of good starts. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

/-- `none` counts good starts. `some b` charges the block cost in scheme `b`. -/
abbrev Charge := Option Bool
def charge (r : Charge) (m : ℕ) (e : ℝ) (p : Box) : ℝ :=
  match r with
  | none => mark m e
  | some b => cost b m e p

@[fun_prop] lemma meas_charge (r : Charge) {α : Type*} [MeasurableSpace α]
    {m : α → ℕ} {e : α → ℝ} {p : α → Box}
    (hm : Measurable m) (he : Measurable e) (hp : Measurable p) :
    Measurable (fun x ↦ charge r (m x) (e x) (p x)) := by
  cases r <;> simp only [charge] <;> fun_prop

lemma charge_nn (r : Charge) (m : ℕ) (e : ℝ) (p : Box) : 0 ≤ charge r m e p := by
  cases r
  · exact (mark_range ..).1
  · exact cost_nn ..

lemma charge_bound (r : Charge) (m : ℕ) {e : ℝ} (he : 0 ≤ e) (p : Box) :
    charge r m e p + budget (last m p) (finish m e p) ≤ budget m e := by
  cases r with
  | some b => exact cost_bound b m he p
  | none =>
    have a : (k₀ m p : ℝ) + err m e p.1 ≤ m + e :=
      (resid m e p.1).trans_le (mul_le_of_le_one_right (by positivity) (top _))
    have c : (last m p : ℝ) + finish m e p ≤ (k₀ m p : ℝ) + err m e p.1 :=
      (resid (k₀ m p) (err m e p.1) p.2).trans_le
        (mul_le_of_le_one_right (add_nonneg (by positivity) (elo he _)) (top _))
    have b : mark m e + (last m p:ℝ) ≤ m := by
      by_cases hm : 0 < m
      · have h : (last m p : ℝ) + 1 ≤ m := by exact_mod_cast last_lt hm p
        linarith [(mark_range m e).2]
      · simp [Nat.eq_zero_of_not_pos hm,mark,Good,last,k₀]
    simp only [charge, budget]
    linarith

def term (r : Charge) (m : ℕ) (e : ℝ) (w : Ω) : ℕ → ℝ
  | 0 => charge r m e (w 0)
  | i+1 => term r (last m (w 0)) (finish m e (w 0)) (tl w) i

def total (r : Charge) (m : ℕ) (e : ℝ) (w : Ω) := ∑' i, term r m e w i
def value (r : Charge) (m : ℕ) (e : ℝ) := ∫ w, total r m e w
abbrev D (b : Bool) := value (some b)
abbrev countGood := value none

lemma term_nn (r : Charge) (m : ℕ) (e : ℝ) (w : Ω) (i : ℕ) : 0 ≤ term r m e w i := by
  induction i generalizing m e w with
  | zero => exact charge_nn ..
  | succ i ih => exact ih _ _ _

lemma sum_bound (r : Charge) (m : ℕ) {e : ℝ} (he : 0 ≤ e) (w : Ω) (n : ℕ) :
    (∑ i ∈ range n, term r m e w i) ≤ budget m e := by
  induction n generalizing m e w with
  | zero => simpa using budget_nn m he
  | succ n ih =>
    rw [sum_range_succ',add_comm]
    exact (add_le_add_right (ih _ (finish_nn m he (w 0)) (tl w)) _).trans
      (charge_bound r m he (w 0))

lemma term_sum (r : Charge) (m : ℕ) {e : ℝ} (he : 0 ≤ e) (w : Ω) :
    Summable (term r m e w) :=
  summable_of_sum_range_le (term_nn r m e w) (sum_bound r m he w)

lemma total_nn (r : Charge) (m : ℕ) (e : ℝ) (w : Ω) : 0 ≤ total r m e w :=
  tsum_nonneg (term_nn r m e w)

lemma total_bound (r : Charge) (m : ℕ) {e : ℝ} (he : 0 ≤ e) (w : Ω) :
    total r m e w ≤ budget m e :=
  Real.tsum_le_of_sum_range_le (term_nn r m e w) (sum_bound r m he w)

lemma term_meas (r : Charge) (m : ℕ) (e : ℝ) (i : ℕ) :
    Measurable (fun w ↦ term r m e w i) := by
  suffices Measurable (fun z : ℕ × ℝ × Ω ↦ term r z.1 z.2.1 z.2.2 i) from
    this.comp (show Measurable (fun w : Ω ↦ (m,e,w)) by fun_prop)
  induction i with
  | zero => simp only [term]; fun_prop
  | succ i ih =>
    exact ih.comp (show Measurable (fun z : ℕ × ℝ × Ω ↦
      (last z.1 (z.2.2 0),finish z.1 z.2.1 (z.2.2 0),tl z.2.2)) by fun_prop)

lemma int_total (r : Charge) (m : ℕ) {e : ℝ} (he : 0 ≤ e) : Integrable (total r m e) := by
  refine bounded ?_ (budget m e) fun w ↦ by
    rw [abs_of_nonneg (total_nn ..)]; exact total_bound r m he w
  apply measurable_of_tendsto_metrizable
    (f := fun n w ↦ ∑ i ∈ range n, term r m e w i)
  · exact fun n ↦ Finset.measurable_fun_sum _ fun i _ ↦ term_meas _ _ _ _
  · exact tendsto_pi_nhds.mpr fun w ↦ (term_sum r m he w).hasSum.tendsto_sum_nat

lemma value_nn (r : Charge) (m : ℕ) (e : ℝ) : 0 ≤ value r m e :=
  integral_nonneg (total_nn r m e)

lemma value_bound (r : Charge) (m : ℕ) {e : ℝ} (he : 0 ≤ e) : value r m e ≤ budget m e := by
  simpa [value] using integral_mono (int_total r m he) (integrable_const (budget m e))
    (total_bound r m he)

def cont (r : Charge) (m : ℕ) (e : ℝ) (p : Box) := value r (last m p) (finish m e p)
def bill (r : Charge) (m : ℕ) (e : ℝ) (p : Box) := charge r m e p + cont r m e p

lemma bill_eq (r : Charge) (m : ℕ) {e : ℝ} (he : 0 ≤ e) (p : Box) :
    bill r m e p = ∫ w, total r m e (push p w) := by
  have h : ∀ w, total r m e (push p w) =
      charge r m e p + total r (last m p) (finish m e p) w :=
    fun w ↦ (term_sum r m he (push p w)).tsum_eq_zero_add
  simp_rw [h]
  rw [integral_add (integrable_const _) (int_total r _ (finish_nn m he p))]
  simp [bill, cont, value]

lemma int_bill (r : Charge) (m : ℕ) {e : ℝ} (he : 0 ≤ e) : Integrable (bill r m e) := by
  have h := prepend_preserving.integrable_comp_of_integrable (int_total r m he)
  rw [show bill r m e = _ from funext (bill_eq r m he)]
  exact h.integral_prod_left

lemma value_eq (r : Charge) (m : ℕ) {e : ℝ} (he : 0 ≤ e) :
    value r m e = ∫ p, bill r m e p := by
  rw [value,fold_tape (int_total r m he)]
  simp_rw [bill_eq r m he]

lemma value_step (r : Charge) (m : ℕ) {e : ℝ} (he : 0 ≤ e) :
    Integrable (cont r m e) ∧
    value r m e = (∫ p, charge r m e p) + ∫ p, cont r m e p := by
  have i : Integrable (charge r m e) := by
    cases r
    · exact integrable_const _
    · exact int_cost _ _ he
  have j : Integrable (cont r m e) := by
    have h : Integrable (fun p ↦ bill r m e p - charge r m e p) := (int_bill r m he).sub i
    simpa [bill] using h
  exact ⟨j,(value_eq r m he).trans (integral_add i j)⟩

end ABT

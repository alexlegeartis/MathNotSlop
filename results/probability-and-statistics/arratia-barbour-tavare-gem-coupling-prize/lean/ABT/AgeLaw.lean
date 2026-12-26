import ABT.Permutation
import ABT.Law

/-! Identify the law of the entire output with normalized counting measure. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

def pairs (a : Lengths) : Cycles := fun i ↦ (a (2*i),a (2*i+1))

lemma pairs_push (x y : ℕ) (a : Lengths) :
    pairs (push x (push y a)) = push (x,y) (pairs a) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [pairs, Nat.mul_succ, push_succ]

lemma avg_pair (m : ℕ) {f : Cycles → ℝ} (hf : ∀ a, |f a| ≤ 1) :
    avg m (fun a ↦ f (pairs a)) =
      ∫ p : Box, avg (last m p) (fun a ↦ f (push (drops m (k₀ m p,last m p)) (pairs a))) := by
  let g := fun z : ℕ × ℕ ↦ avg z.2 (fun a ↦ f (push (drops m z) (pairs a)))
  have h : Integrable (fun p ↦ g (k₀ m p,last m p)) := by
    refine abs_int ((measurable_of_countable g).comp
      (show Measurable (fun p ↦ (k₀ m p,last m p)) by fun_prop)) ?_
    exact fun p ↦ avg_bound (f := fun a ↦ f (push (drops m (k₀ m p,last m p)) (pairs a)))
      (fun _ ↦ hf _) _
  change avg m (fun a ↦ f (pairs a)) = ∫ p, g (k₀ m p,last m p)
  have hbox : (∫ p, g (k₀ m p,last m p)) = ∫ u : U, ∫ v : U, g (k₀ m (u,v), last m (u,v)) :=
    integral_prod _ h
  rw [avg_next m (f := fun a ↦ f (pairs a)) (fun _ ↦ hf _), hbox]
  apply integral_congr_ae
  refine ae_of_all _ fun s ↦ ?_
  dsimp only
  rw [avg_next (step m s) (f := fun a ↦ f (pairs (push (m-step m s) a))) (fun _ ↦ hf _)]
  simp only [g,k₀,last,drops,pairs_push]

theorem natural_permutation (m : ℕ) (e : ℝ) {f : Cycles → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) :
    (∫ w, f (cycles false m e w)) = avg m (fun a ↦ f (pairs a)) := by
  induction m using Nat.strong_induction_on generalizing e f with
  | h m ih =>
    by_cases hm : m = 0
    · simp [hm,cycles_zero]; rfl
    have hi : Integrable (fun w ↦ f (cycles false m e w)) :=
      abs_int (hf.comp (meas_cycles ..)) (fun _ ↦ hb _)
    rw [fold_tape hi, avg_pair m hb]
    simp only [cycles_push,mid_false]
    apply integral_congr_ae
    refine ae_of_all _ fun p ↦ ?_
    exact ih _ (last_lt (Nat.pos_of_ne_zero hm) p) (finish m e p)
      (f := fun y ↦ f (push (drops m (k₀ m p,last m p)) y))
      (hf.comp (meas_push measurable_const measurable_id)) (fun y ↦ hb _)

/-- Normalized counting over all actual permutations, for any bounded measurable
test on the whole sequence of consecutive pairs. The test is normalized to 1. -/
theorem permutation_law (m : ℕ) (e : ℝ) {f : Cycles → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) :
    (∫ w, f (cycles true m e w)) =
      (∑ σ : PermN m, f (pairs (age m σ))) / Fintype.card (PermN m) :=
  (cycles_test m e hf hb).trans (natural_permutation m 0 hf hb)

end ABT

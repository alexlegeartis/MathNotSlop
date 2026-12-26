import ABT.Frequency

/-! A lower bound on the expected number of good block starts, including the current one. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

def potential (m : ℕ) (e : ℝ) : ℝ := mark m e + η/4 * (H m - H cutoff - 2*e)

lemma int_potential (m : ℕ) {e : ℝ} (he : 0 ≤ e) :
    Integrable (fun p ↦ potential (last m p) (finish m e p)) :=
  (int_nextMark m e).add ((((int_lastH m).sub (integrable_const (H cutoff))).sub
    ((int_finish m he).const_mul 2)).const_mul (η/4))

lemma potential_step {m : ℕ} (hm : cutoff ≤ m) {e : ℝ} (he : 0 ≤ e) :
    potential m e ≤ mark m e + ∫ p, potential (last m p) (finish m e p) := by
  change mark m e + η/4 * (H m - H cutoff - 2*e) ≤ mark m e +
    ∫ p, nextMark m e p + η/4 * (H (last m p) - H cutoff - 2*finish m e p)
  have i : Integrable (fun p ↦ H (last m p) - H cutoff) := (int_lastH m).sub (integrable_const (H cutoff))
  have j := (int_finish m he).const_mul (2:ℝ)
  have k : Integrable (fun p ↦ H (last m p) - H cutoff - 2 * finish m e p) := i.sub j
  rw [integral_add (int_nextMark m e) (k.const_mul _), integral_const_mul,
    integral_sub i j, integral_const_mul, integral_sub (int_lastH _) (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  have a := mean_finish m he
  have b := drift_pair m
  rcases le_total e 4 with h|h
  · have c := good_frequency hm he h
    unfold η at *
    linarith
  · have c : 0 ≤ ∫ p, nextMark m e p := integral_nonneg fun p ↦ (mark_range _ _).1
    unfold η
    linarith

lemma potential_small {m : ℕ} (hm : m ≤ cutoff) {e : ℝ} (he : 0 ≤ e) :
    potential m e ≤ mark m e := by
  unfold potential η
  linarith [H_mono hm]

end ABT

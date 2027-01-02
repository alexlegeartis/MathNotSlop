import PeakSplit
import RowLaw
import Mathlib.MeasureTheory.Measure.Real
open MeasureTheory Set Finset
namespace ER

lemma peak_meas {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    (v : I → Ω → ℕ) (hv : ∀ i, Measurable (v i)) (h : ℕ) (p : Bool) :
    MeasurableSet {w : Ω | peak (fun i => v i w) h p} := by
  have E : ∀ i, MeasurableSet {w : Ω | v i w = h} :=
    fun i => measurableSet_eq_fun (hv i) measurable_const
  have L : ∀ i, MeasurableSet {w : Ω | v i w ≤ h} :=
    fun i => measurableSet_le (hv i) measurable_const
  cases p
  · simp only [peak,Bool.false_eq_true,if_false,peak0,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt (hv i) measurable_const
  · simp only [peak,if_true,peak1,Set.ofPred_and,Set.ofPred_forall,Set.ofPred_exists]
    refine (MeasurableSet.iInter L).inter (MeasurableSet.iUnion fun i => (E i).inter ?_)
    apply MeasurableSet.iInter; intro j
    by_cases he : j = i
    · simp [he]
    · simp only [he,imp_false]
      exact (E j).compl

def AS (h : ℕ) (p : Bool) : Set Seq := {w | A w h p}
def BS (x h : ℕ) (p : Bool) : Set Seq := {w | B w x h p}
def BF (x h : ℕ) (p : Bool) : Set (Fin (x+1) → ℕ) :=
  {u | peak (fun i : Fin x => u i.castSucc + u i.succ + 1) h p}

lemma AS_meas (h : ℕ) (p : Bool) : MeasurableSet (AS h p) := by
  apply peak_meas (fun i : ℕ => fun w : Seq => w i + w (i+1)) _ h p
  intro i
  have H1 : Measurable (fun w : Seq => w i) := measurable_pi_apply i
  have H2 : Measurable (fun w : Seq => w (i+1)) := measurable_pi_apply (i+1)
  exact H1.add H2

lemma BF_meas (x h : ℕ) (p : Bool) : MeasurableSet (BF x h p) := by
  apply peak_meas (fun i : Fin x => fun u : Fin (x+1) → ℕ => u i.castSucc + u i.succ + 1) _ h p
  intro i
  have H1 : Measurable (fun u : Fin (x+1) → ℕ => u i.castSucc) := measurable_pi_apply i.castSucc
  have H2 : Measurable (fun u : Fin (x+1) → ℕ => u i.succ) := measurable_pi_apply i.succ
  exact (H1.add H2).add (measurable_const (a := 1))

lemma BS_eq (x h : ℕ) (p : Bool) : BS x h p = pref x ⁻¹' BF x h p := by
  rfl

lemma pref_meas (x : ℕ) : Measurable (pref x) := measurable_pi_lambda _ fun i => measurable_pi_apply i.val

lemma BS_meas (x h : ℕ) (p : Bool) : MeasurableSet (BS x h p) := by
  rw [BS_eq]
  exact pref_meas x (BF_meas x h p)

noncomputable def AP (D : RowInput) (k h : ℕ) (p : Bool) : ℝ := (D.Y k).real (AS h p)
noncomputable def BP (D : RowInput) (k x h : ℕ) (p : Bool) : ℝ := (D.Z k).real (BS x h p)

noncomputable def a (C e : ℝ) (h : ℕ) : ℝ := C*(h:ℝ)^(-1/2+e)
noncomputable def central (e : ℝ) (h k : ℕ) : Prop :=
  |2*(k:ℝ)-(h:ℝ)| ≤ (h:ℝ)^(1/2+e)
def pp (p : Bool) : ℕ := if p then 2 else 1

/-- Tóth 2001 Proposition 1, (4.15)--(4.17), p.491.
B here has x transitions, hence equals the paper's B_{x+1,h,q}. -/
def TothInput (D : RowInput) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧
  ∀ h : ℕ, 0 < h → ∀ k ≤ h, ∀ p : Bool,
    (∀ X : Finset ℕ, (∑ x ∈ X, BP D k x h p) ≤ C*h) ∧
    ((central e h k ∨ p = true) →
      AP D k h p ≤ (a C e h)^(pp p) ∧
      ∀ X : Finset ℕ, (∑ x ∈ X, BP D k x h p) ≤ h*(a C e h)^(pp p))

lemma AP_nonneg (D : RowInput) (k h : ℕ) (p : Bool) : 0 ≤ AP D k h p :=
  ENNReal.toReal_nonneg
lemma BP_nonneg (D : RowInput) (k x h : ℕ) (p : Bool) : 0 ≤ BP D k x h p :=
  ENNReal.toReal_nonneg

lemma AP_le_one (D : RowInput) (k h : ℕ) (p : Bool) : AP D k h p ≤ 1 := by
  haveI := (D.Ylaw k).1
  unfold AP
  rw [← probReal_univ (μ := D.Y k)]
  exact measureReal_mono (Set.subset_univ _)

lemma B_terminal (w : Seq) (x h : ℕ) (p : Bool) (hx : 0 < x)
    (H : B w x h p) : w x ≤ h := by
  have hi : x-1<x := by omega
  let i : Fin x := ⟨x-1,hi⟩
  cases p
  · have H0 := (show peak0 (fun i : Fin x => w i.val + w (i.val+1)+1) h from H) i
    have e : i.val+1=x := by dsimp [i]; omega
    simp only at H0
    rw [e] at H0; omega
  · have H0 := (show peak1 (fun i : Fin x => w i.val + w (i.val+1)+1) h from H).1 i
    have e : i.val+1=x := by dsimp [i]; omega
    simp only at H0
    rw [e] at H0; omega

end ER

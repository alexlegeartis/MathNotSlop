import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.List.OfFn
import Mathlib.Tactic
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace HJ
abbrev Word (m : ℕ) := List (Fin m)
abbrev Sample (m : ℕ) := Word m → Fin m → Set.Ioi (0 : ℝ)
def shift {m : ℕ} (a : Sample m) (w : Word m) : Sample m := fun v i => a (w++v) i
@[simp] lemma shift_nil {m} (a : Sample m) : shift a []=a := by funext v i; rfl
@[simp] lemma shift_append {m} (a : Sample m) (w v : Word m) :
    shift (shift a w) v=shift a (w++v) := by funext u i; simp [shift,List.append_assoc]

def birth {m : ℕ} (a : Sample m) (w : Word m) : ℝ :=
  match w with
  | [] => 0
  | i::v => (a [] i : ℝ) + birth (shift a [i]) v
termination_by w.length
@[simp] lemma birth_nil {m} (a : Sample m) : birth a []=0 := by rw [birth]
lemma birth_cons {m} (a : Sample m) (i : Fin m) (v : Word m) :
    birth a (i::v)=(a [] i : ℝ)+birth (shift a [i]) v := by rw [birth]
lemma birth_append {m} (a : Sample m) (w v : Word m) :
    birth a (w++v)=birth a w+birth (shift a w) v := by
  induction w generalizing a with
  | nil => simp
  | cons i w ih =>
    rw [List.cons_append, birth_cons, birth_cons, ih,shift_append]
    simp only [List.singleton_append]
    ring
lemma birth_snoc {m} (a : Sample m) (w : Word m) (i : Fin m) :
    birth a (w++[i])=birth a w+(a w i : ℝ) := by
  rw [birth_append,birth_cons,birth_nil,add_zero]
  simp [shift]
lemma birth_nonneg {m} (a : Sample m) (w : Word m) : 0≤birth a w := by
  induction w generalizing a with
  | nil => simp
  | cons i w ih =>
    rw [birth_cons]
    exact add_nonneg (a [] i).property.le (ih _)
lemma birth_pos {m} (a : Sample m) {w : Word m} (hw : w≠[]) : 0<birth a w := by
  cases w with
  | nil => contradiction
  | cons i w => rw [birth_cons]; exact add_pos_of_pos_of_nonneg (a [] i).property (birth_nonneg ..)
lemma birth_mono_append {m} (a : Sample m) (w v : Word m) :
    birth a w≤birth a (w++v) := by rw [birth_append]; linarith [birth_nonneg (shift a w) v]

def Agree {m} (r : ℕ) (a b : Sample m) : Prop :=
  ∀ w : Word m, w.length<r → ∀ i, a w i=b w i
lemma Agree.mono {m} {a b : Sample m} {r s : ℕ} (h : Agree r a b) (hs : s≤r) :
    Agree s a b := fun w hw i => h w (hw.trans_le hs) i
lemma Agree.shift {m} {a b : Sample m} {r s : ℕ} (h : Agree r a b) {w : Word m}
    (hs : w.length+s≤r) : Agree s (shift a w) (shift b w) := by
  intro v hv i
  unfold HJ.shift
  apply h
  simp only [List.length_append]
  omega
lemma birth_congr {m} {a b : Sample m} {r} (H : Agree r a b) {w : Word m} (hw : w.length≤r) :
    birth a w=birth b w := by
  induction w generalizing a b r with
  | nil => simp
  | cons i w ih =>
    simp only [List.length_cons] at hw
    rw [birth_cons,birth_cons,H [] (by simp; omega) i]
    congr 1
    exact ih (H.shift (w:=[i]) (s:=w.length) (by simp; omega)) le_rfl

lemma shift_meas {m} (w : Word m) : Measurable (fun a : Sample m => shift a w) :=
  measurable_pi_lambda _ fun v => measurable_pi_apply (w++v)
lemma delay_meas {m} (w : Word m) (i : Fin m) : Measurable (fun a : Sample m => (a w i : ℝ)) :=
  measurable_subtype_coe.comp ((measurable_pi_apply i).comp (measurable_pi_apply w))
lemma birth_meas {m} (w : Word m) : Measurable (fun a : Sample m => birth a w) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [birth_cons]
    exact (delay_meas [] i).add (ih.comp (shift_meas [i]))

-- A bounded strictly positive mark lying inside the true leaf interval.
def mark {m} (a : Sample m) : ℝ := 1/(1+∑ i : Fin m, 1/(a [] i : ℝ))
lemma mark_sum_nonneg {m} (a : Sample m) : 0≤∑ i : Fin m, 1/(a [] i : ℝ) :=
  Finset.sum_nonneg fun i hi => (one_div_pos.mpr (a [] i).property).le
lemma mark_pos {m} (a : Sample m) : 0<mark a := by
  unfold mark
  exact one_div_pos.mpr (by linarith [mark_sum_nonneg a])
lemma mark_le_one {m} (a : Sample m) : mark a≤1 := by
  unfold mark
  apply (div_le_iff₀ (by linarith [mark_sum_nonneg a])).2
  have H := mark_sum_nonneg a
  linarith
lemma mark_le_delay {m} (a : Sample m) (i : Fin m) : mark a≤(a [] i : ℝ) := by
  unfold mark
  have H : 1/(a [] i : ℝ)≤∑ j : Fin m, 1/(a [] j : ℝ) :=
    Finset.single_le_sum (f:=fun i => 1/(a [] i : ℝ)) (fun j _ => (one_div_pos.mpr (a [] j).property).le) (Finset.mem_univ _)
  apply (div_le_iff₀ (by linarith [mark_sum_nonneg a])).2
  have H' := mul_le_mul_of_nonneg_left H (a [] i).property.le
  rw [mul_one_div_cancel (ne_of_gt (a [] i).property)] at H'
  rw [mul_add,mul_one]
  exact H'.trans (le_add_of_nonneg_left (a [] i).property.le)
lemma mark_meas {m} : Measurable (fun a : Sample m => mark a) := by
  unfold mark
  have H (i : Fin m) := delay_meas ([] : Word m) i
  fun_prop
lemma mark_congr {m} {a b : Sample m} {n} (h : Agree n a b) (hn : 0<n) :
    mark a=mark b := by
  unfold mark
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [h [] (by simpa) i]

def Leaf {m} (a : Sample m) (w : Word m) (t : ℝ) : Prop :=
  birth a w≤t ∧ ∀ i : Fin m, t<birth a (w++[i])
def Protected {m} (a : Sample m) (k : ℕ) (t : ℝ) : Prop :=
  ∀ w : Word m, w.length<k → ¬Leaf a w t
lemma marked_leaf {m} (a : Sample m) (w : Word m) (t : ℝ)
    (ht : birth a w≤t) (ht' : t<birth a w+mark (shift a w)) : Leaf a w t := by
  refine ⟨ht,fun i => ?_⟩
  rw [birth_snoc]
  apply ht'.trans_le
  have H := mark_le_delay (shift a w) i
  simpa [shift] using add_le_add_left H (birth a w)
lemma leaf_meas {m} (w : Word m) (t : ℝ) : MeasurableSet {a : Sample m | Leaf a w t} := by
  unfold Leaf
  change MeasurableSet ({a : Sample m | birth a w≤t} ∩ {a : Sample m | ∀ i : Fin m, t<birth a (w++[i])})
  apply (measurableSet_le (birth_meas w) measurable_const).inter
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (birth_meas (w++[i]))
lemma protected_meas {m} (k : ℕ) (t : ℝ) : MeasurableSet {a : Sample m | Protected a k t} := by
  unfold Protected
  rw [Set.setOf_forall]
  refine MeasurableSet.iInter fun w => ?_
  by_cases hw : w.length<k
  · simpa only [hw,true_implies,Set.compl_setOf] using (leaf_meas w t).compl
  · simp [hw]
end HJ

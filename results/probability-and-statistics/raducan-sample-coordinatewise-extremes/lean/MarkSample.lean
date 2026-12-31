import Marked
import Criterion
import Mathlib.Data.Finset.Max
namespace RRRZ
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
lemma iid_map (f : α → β) (hf : MeasurePreserving f μ ν) (n : ℕ) :
    MeasurePreserving (fun z : Fin n → α => fun i => f (z i)) (iid μ n) (iid ν n) := by
  refine ⟨measurable_pi_lambda _ (fun i => hf.measurable.comp (measurable_pi_apply i)),?_⟩
  unfold iid
  letI (i : Fin n) : SigmaFinite (μ.map f) := hf.map_eq ▸ inferInstance
  rw [Measure.pi_map_pi (fun i : Fin n => hf.aemeasurable)]
  simp [hf.map_eq]

lemma iid_pair_proj (n : ℕ) (i j : Fin (n+2)) (h : j ≠ i) :
    MeasurePreserving (fun z : Fin (n+2) → α => (z i,z j)) (iid μ (n+2)) (μ.prod μ) := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  have hp1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => μ) i
  have hp2 := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) k
  have hp3 := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ μ (iid μ n))
  have hp : MeasurePreserving (fun z : Fin (n+2) → α =>
        ((z i,z (i.succAbove k)),fun l => z (i.succAbove (k.succAbove l))))
      (iid μ (n+2)) ((μ.prod μ).prod (iid μ n)) :=
    hp3.comp ((MeasurePreserving.id μ).prod hp2 |>.comp hp1)
  exact (measurePreserving_fst (μ:=μ.prod μ) (ν:=iid μ n)).comp hp

lemma unif_diag_null : (unif.prod unif) {z : ℝ × ℝ | z.1=z.2} = 0 := by
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have he (x : ℝ) : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1=z.2} = {x} := by
    ext y; simp [eq_comm]
  simp [he]
lemma unif_distinct (n : ℕ) : ∀ᵐ z ∂iid unif n, Function.Injective z := by
  classical
  cases n with
  | zero => exact Eventually.of_forall (fun z i j _ => Fin.elim0 i)
  | succ n =>
    cases n with
    | zero => exact Eventually.of_forall (fun z i j _ => Fin.ext (by omega))
    | succ n =>
      have h (i j : Fin (n+2)) : ∀ᵐ z ∂iid unif (n+2), i ≠ j → z i ≠ z j := by
        by_cases hij : i=j
        · exact Eventually.of_forall (fun _ h => False.elim (h hij))
        · have mp := iid_pair_proj unif n i j (Ne.symm hij)
          have H : ∀ᵐ z : ℝ×ℝ ∂unif.prod unif, z.1≠z.2 := by rw [ae_iff]; simpa using unif_diag_null
          exact (mp.quasiMeasurePreserving.ae H).mono (fun z H _ => H)
      filter_upwards [ae_all_iff.2 (fun i => ae_all_iff.2 (h i))] with z hz
      intro i j hEq
      by_contra hne
      exact hz i j hne hEq

variable [MeasurableSingletonClass α]
lemma marked_fst (n : ℕ) : MeasurePreserving (fun z : Fin n → α×ℝ => fun i => (z i).1)
    (iid (markedMeasure μ) n) (iid μ n) :=
  iid_map (markedMeasure μ) μ Prod.fst measurePreserving_fst n
lemma marked_snd (n : ℕ) : MeasurePreserving (fun z : Fin n → α×ℝ => fun i => (z i).2)
    (iid (markedMeasure μ) n) (iid unif n) :=
  iid_map (markedMeasure μ) unif Prod.snd measurePreserving_snd n
lemma marked_marks_distinct (n : ℕ) :
    ∀ᵐ z ∂iid (markedMeasure μ) n, Function.Injective (fun i => (z i).2) :=
  (marked_snd μ n).quasiMeasurePreserving.ae (unif_distinct n)

variable (R : α → α → Prop)
lemma marked_win_iff (hrefl : ∀ x, R x x) {n : ℕ} (z : Fin n → α×ℝ)
    (hz : Function.Injective (fun i => (z i).2)) :
    z ∈ win (markRel R) n ↔ (fun i => (z i).1) ∈ win R n := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,fun j hj => (hi j hj).1⟩
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    let A : Finset (Fin n) := Finset.univ.filter (fun j => (z j).1=(z i).1)
    have hA : A.Nonempty := ⟨i,by simp [A]⟩
    obtain ⟨k,hk,hmin⟩ := A.exists_min_image (fun j => (z j).2) hA
    have Hk : (z k).1=(z i).1 := (Finset.mem_filter.mp hk).2
    refine mem_iUnion.mpr ⟨k,?_⟩
    intro j hj
    have Hrel : R (z j).1 (z k).1 := by
      rw [Hk]
      by_cases hji : j=i
      · rw [hji]; exact hrefl _
      · exact hi j hji
    refine ⟨Hrel,?_⟩
    by_cases hEq : (z j).1=(z k).1
    · have hJ : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEq.trans Hk⟩
      exact Or.inr (lt_of_le_of_ne (hmin j hJ) (fun h => hj (hz h).symm))
    · exact Or.inl hEq
lemma marked_win_real (hr : MeasurableSet (relSet R)) (hrefl : ∀ x, R x x) (n : ℕ) :
    (iid (markedMeasure μ) n).real (win (markRel R) n) = (iid μ n).real (win R n) := by
  have H : win (markRel R) n =ᵐ[iid (markedMeasure μ) n]
      (fun z : Fin n → α×ℝ => fun i => (z i).1) ⁻¹' win R n := by
    filter_upwards [marked_marks_distinct μ n] with z hz
    exact propext (marked_win_iff R hrefl z hz)
  rw [measureReal_congr H,(marked_fst μ n).measureReal_preimage (win_meas R hr n).nullMeasurableSet]
lemma marked_both_real (U : α → α → Prop) (hR : MeasurableSet (relSet R)) (hU : MeasurableSet (relSet U))
    (hRr : ∀ x,R x x) (hUr : ∀ x,U x x) (n : ℕ) :
    (iid (markedMeasure μ) n).real (win (markRel R) n ∩ win (markRel U) n) =
      (iid μ n).real (win R n ∩ win U n) := by
  have H : (win (markRel R) n ∩ win (markRel U) n : Set (Fin n → α×ℝ)) =ᵐ[iid (markedMeasure μ) n]
      (fun z : Fin n → α×ℝ => fun i => (z i).1) ⁻¹' (win R n ∩ win U n) := by
    filter_upwards [marked_marks_distinct μ n] with z hz
    exact propext (and_congr (marked_win_iff R hRr z hz) (marked_win_iff U hUr z hz))
  rw [measureReal_congr H,(marked_fst μ n).measureReal_preimage ((win_meas R hR n).inter (win_meas U hU n)).nullMeasurableSet]
end
end RRRZ
#print axioms RRRZ.marked_win_real
#print axioms RRRZ.marked_both_real

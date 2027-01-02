import Dependence
namespace Joag
open MeasureTheory
noncomputable section
/-- The lower-CDF definition in Joag-Dev–Shepp–Vitale (3.2), p.124. -/
def LowerPQD (ν : Measure Ω) (U V : Ω → ℝ) : Prop :=
  ∀ s t : ℝ, ν.real {x | U x ≤ s} * ν.real {x | V x ≤ t} ≤
       ν.real {x | U x ≤ s ∧ V x ≤ t}
lemma bool_event_cov (E F : Ω → Bool) :
    P.real {x | E x = true} * P.real {x | F x = true} ≤
        P.real {x | E x = true ∧ F x = true} ↔ 0 ≤ C (ind E) (ind F) := by
  rw [event_joint,event_prob,event_prob,event_prob,C_ind]
  constructor <;> intro H <;> nlinarith
lemma ind_compl (E : Ω → Bool) :
    ind (fun x => !(E x)) = fun x => 1 + (-1)*ind E x := by
  funext x
  cases h:E x <;> simp [h,ind,bit]
lemma C_compl (E F : Ω → Bool) :
    C (ind (fun x => !(E x))) (ind (fun x => !(F x))) = C (ind E) (ind F) := by
  rw [ind_compl E,ind_compl F]
  simp only [C_add,C_const,C_scale,zero_add]
  rw [C_symm (ind E) (fun x => 1 + (-1)*ind F x)]
  simp only [C_add,C_const,C_scale,zero_add]
  rw [C_symm (ind F) (ind E)]
  ring
lemma upper_lower_threshold (f g : Ω → ℝ) (s t : ℝ) :
    (P.real {x | s < f x} * P.real {x | t < g x} ≤ P.real {x | s < f x ∧ t < g x}) ↔
    (P.real {x | f x ≤ s} * P.real {x | g x ≤ t} ≤ P.real {x | f x ≤ s ∧ g x ≤ t}) := by
  have H := bool_event_cov (threshold f s) (threshold g t)
  have L := bool_event_cov (fun x => !(threshold f s x)) (fun x => !(threshold g t x))
  simp only [threshold,decide_eq_true_eq] at H
  have L' :
      (P.real {x | f x ≤ s} * P.real {x | g x ≤ t} ≤ P.real {x | f x ≤ s ∧ g x ≤ t}) ↔
      0 ≤ C (ind (fun x => !(threshold f s x))) (ind (fun x => !(threshold g t x))) := by
    simpa [threshold,not_lt] using L
  rw [C_compl] at L'
  exact H.trans L'.symm
theorem pqd_iff_lower (f g : Ω → ℝ) : PQD P f g ↔ LowerPQD P f g := by
  constructor <;> intro h s t
  · exact (upper_lower_threshold f g s t).mp (h s t)
  · exact (upper_lower_threshold f g s t).mpr (h s t)
end
end Joag

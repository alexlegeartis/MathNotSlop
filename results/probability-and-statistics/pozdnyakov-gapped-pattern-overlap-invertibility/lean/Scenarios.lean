import Terminal
import Principles
import Count
open scoped BigOperators
namespace Poz
noncomputable section
variable {A:Type*} [DecidableEq A] [Fintype A]

/-- The actual finite set of distinct compressed source templates, each
represented by a motif observable at the first completion. -/
def Model.scenarios (m:Model A) (r:Bool) : Set (List (Option A)) :=
  {T | ∃ v, m.motif v ∧ m.good v ∧ m.template r v=T}

lemma scenarios_finite (m:Model A) (r:Bool) : (m.scenarios r).Finite := by
  apply (shortFinite (A:=Option A) m.maxLen).subset
  intro T hT
  obtain ⟨v,hv,_,rfl⟩:=hT
  change (m.template r v).length≤m.maxLen
  rw [template_length]; exact hv.2.1

noncomputable instance scenarioFintype (m:Model A) (r:Bool) : Fintype (m.scenarios r) :=
  (scenarios_finite m r).fintype

abbrev Scenario (m:Model A) (r:Bool) := ↥(m.scenarios r)

noncomputable def representative {m:Model A} {r:Bool} (i:Scenario m r) : List A := Classical.choose i.property
lemma rep_motif {m:Model A} {r:Bool} (i:Scenario m r) : m.motif (representative i) :=
  (Classical.choose_spec i.property).1
lemma rep_good {m:Model A} {r:Bool} (i:Scenario m r) : m.good (representative i) :=
  (Classical.choose_spec i.property).2.1
lemma rep_template {m:Model A} {r:Bool} (i:Scenario m r) : m.template r (representative i)=i.val :=
  (Classical.choose_spec i.property).2.2
lemma rep_length {m:Model A} {r:Bool} (i:Scenario m r) : (representative i).length=i.val.length := by
  rw [←rep_template i,template_length]
lemma scenario_nonempty {m:Model A} {r:Bool} (i:Scenario m r) : i.val≠[] := by
  apply List.ne_nil_iff_length_pos.mpr
  rw [←rep_length i]
  exact motif_length_pos (rep_motif i)
lemma scenario_len {m:Model A} {r:Bool} (i:Scenario m r) : i.val.length≤m.maxLen := by
  rw [←rep_length i]
  exact (rep_motif i).2.1

/-- The source matrix W(α): rows are ending scenarios, columns teams. -/
def overlapMatrix {m:Model A} {r:Bool} (π:A→ℝ) (α:ℝ) (i j:Scenario m r) : ℝ :=
  overlap π α j.val i.val

/-- First-entrant coefficient matrix. Diagonal positive; off diagonal entries
can only go to longer templates or equally long strictly less marked ones. -/
def firstMatrix {m:Model A} {r:Bool} (π:A→ℝ) (i j:Scenario m r) : ℝ :=
  pay π ((representative i).map some) j.val
lemma first_diag {π:A→ℝ} (hp:∀ a,0<π a) {m:Model A} {r:Bool} (i:Scenario m r) :
    firstMatrix π i i≠0 := by
  apply ne_of_gt
  unfold firstMatrix
  rw [←rep_template i,pay_pos_iff hp]
  exact template_fits_self m r _
lemma first_shape {π:A→ℝ} (hp:∀ a,0<π a) {m:Model A} {r:Bool} (hr:m.allowed r)
    (i j:Scenario m r) (hne:j≠i) (hz:firstMatrix π i j≠0) :
    i.val.length<j.val.length ∨ (i.val.length=j.val.length ∧ weight j.val<weight i.val) := by
  have hpos:0<firstMatrix π i j := lt_of_le_of_ne (pay_nonneg hp _ _) (Ne.symm hz)
  have hf: Fits ((representative i).map some) j.val := (pay_pos_iff hp _ _).mp hpos
  have hlen:=hf.1
  rw [List.length_map,rep_length i] at hlen
  rcases hlen.lt_or_eq with h|h
  · exact Or.inl h
  · right; refine ⟨h,?_⟩
    have hf' : Fits (((representative i).drop 0).map some) (m.template r (representative j)) := by
      simpa only [List.drop_zero,rep_template] using hf
    have H := (suffix_fit_iff hr (rep_motif i) (rep_motif j) (Nat.zero_le _)).mp hf'
    simp only [List.drop_zero,rep_template] at H
    rcases strict_weight h H with e|e
    · exact False.elim (hne (Subtype.ext e.symm))
    · exact e

end
end Poz

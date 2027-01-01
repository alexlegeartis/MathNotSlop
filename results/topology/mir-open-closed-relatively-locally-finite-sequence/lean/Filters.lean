import Levels
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Cofinite

namespace Mir
open Set Filter

noncomputable def chosen (s : Selector) : Ultrafilter D :=
  Ultrafilter.map s.seq (Filter.hyperfilter ℕ)

theorem chosen_free (s : Selector) : (chosen s : Filter D)≤cofinite := by
  rw [chosen,Ultrafilter.coe_map]
  exact (Filter.map_mono hyperfilter_le_cofinite).trans s.inj.tendsto_cofinite

theorem chosen_mem (s : Selector) : range s.seq∈chosen s := by
  rw [chosen,Ultrafilter.mem_map]
  exact Filter.mem_of_superset Filter.univ_mem (fun n _ ↦ ⟨n,rfl⟩)

def P := {p : Ultrafilter D // p∈range chosen}

noncomputable def selected (s : Selector) : P := ⟨chosen s,⟨s,rfl⟩⟩
noncomputable def rep (p : P) : Selector := p.property.choose
theorem rep_eq (p : P) : chosen (rep p)=p.val := p.property.choose_spec
theorem rep_inj : Function.Injective rep := by
  intro p q e
  apply Subtype.ext
  rw [←rep_eq p,←rep_eq q,e]

noncomputable def core (p : P) : Set D := range (rep p).seq
theorem core_sparse (p : P) : Sparse (core p) := (rep p).sparse
theorem core_mem (p : P) : core p∈p.val := by
  rw [←rep_eq p]
  exact chosen_mem _
theorem free_p (p : P) : (p.val : Filter D)≤cofinite := by
  rw [←rep_eq p]
  exact chosen_free _
theorem finite_avoid (p : P) {S : Set D} (hS : S.Finite) : Sᶜ∈p.val :=
  free_p p hS.compl_mem_cofinite
theorem finite_not_mem (p : P) {S : Set D} (hS : S.Finite) : S∉p.val :=
  Ultrafilter.compl_mem_iff_notMem.mp (finite_avoid p hS)

theorem selected_contains (s : Selector) {T : Set D} (hT : ∀ n,s.seq n∈T) :
    T∈(selected s).val := Filter.mem_of_superset (chosen_mem s) (by
      intro d hd; obtain ⟨n,rfl⟩ := hd; exact hT n)

theorem two_selected (T : Set D) (hT : T.Infinite) :
    ∃ p q : P, p≠q ∧ T∈p.val ∧ T∈q.val := by
  obtain ⟨s,hs⟩ := selector_exists T hT
  let p := selected (evenSel s)
  let q := selected (oddSel s)
  have he : p≠q := by
    intro h
    have hm : range (evenSel s).seq∈p.val := chosen_mem _
    have hn : range (oddSel s).seq∈q.val := chosen_mem _
    rw [←h] at hn
    obtain ⟨d,hd,he⟩ := Ultrafilter.nonempty_of_mem (inter_mem hm hn)
    exact (Set.disjoint_left.mp (even_odd_disjoint s)) hd he
  exact ⟨p,q,he,selected_contains _ (fun n ↦ hs (2*n)),
    selected_contains _ (fun n ↦ hs (2*n+1))⟩

theorem separate_filters (p q : P) (h : p≠q) :
    ∃ B : Set D, B∈p.val ∧ Bᶜ∈q.val := by
  by_contra! h'
  have hl : (q.val : Filter D)≤(p.val : Filter D) := by
    intro B hB
    by_contra hq
    exact h' B hB (Ultrafilter.compl_mem_iff_notMem.mpr hq)
  exact h (Subtype.ext (Ultrafilter.eq_of_le hl).symm)

theorem selected_branch_inj : Function.Injective (fun t : ℕ→Bool ↦ selected (branchSel t)) := by
  intro t u e
  by_contra h
  let p := selected (branchSel t)
  let q := selected (branchSel u)
  have h1 : range (branchSel t).seq∈p.val := chosen_mem _
  have h2 : range (branchSel u).seq∈q.val := chosen_mem _
  change p=q at e
  rw [←e] at h2
  exact finite_not_mem p (branches_finite_inter h) (inter_mem h1 h2)

end Mir

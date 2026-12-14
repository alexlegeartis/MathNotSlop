import Thinning

namespace OSP.Erdos827
noncomputable section
variable {V C : Type*} [DecidableEq V]

theorem delete_present_conflicts (F : Finset C) (support : C → Finset V)
    (nonempty_support : ∀ k ∈ F, (support k).Nonempty) (U : Finset V) :
    ∃ Z ⊆ U, (∀ k ∈ F, ¬support k ⊆ Z) ∧
      U.card ≤ Z.card + (F.filter (fun a => support a ⊆ U)).card := by
  classical
  have aux : ∃ Z ⊆ U, (∀ k ∈ F, ¬support k ⊆ Z) ∧
      U.card ≤ Z.card + (F.filter (fun a => support a ⊆ U)).card := by
    induction F using Finset.induction_on with
    | empty => exact ⟨U,Finset.Subset.rfl,by simp⟩
    | @insert a S ha ih =>
      obtain ⟨Z,hZU,hZ,hsize⟩ := ih (fun k hk => nonempty_support k (Finset.mem_insert_of_mem hk))
      rw [Finset.filter_insert]
      by_cases hx : support a ⊆ Z
      · have hU : support a ⊆ U := hx.trans hZU
        obtain ⟨v,hv⟩ := nonempty_support a (Finset.mem_insert_self a S)
        have hvZ := hx hv
        refine ⟨Z.erase v,(Finset.erase_subset _ _).trans hZU,?_,?_⟩
        · intro k hk hh
          rcases Finset.mem_insert.mp hk with rfl|hk
          · exact (Finset.notMem_erase _ _) (hh hv)
          · exact hZ k hk (hh.trans (Finset.erase_subset _ _))
        · rw [if_pos hU,Finset.card_insert_of_notMem (fun hh => ha (Finset.mem_filter.mp hh).1),
            Finset.card_erase_of_mem hvZ]
          have hpos : 0<Z.card := Finset.card_pos.mpr ⟨v,hvZ⟩
          omega
      · refine ⟨Z,hZU,?_,?_⟩
        · intro k hk
          rcases Finset.mem_insert.mp hk with rfl|hk
          · exact hx
          · exact hZ k hk
        · by_cases hU : support a ⊆ U
          · rw [if_pos hU,Finset.card_insert_of_notMem (fun hh => ha (Finset.mem_filter.mp hh).1)]
            omega
          · rwa [if_neg hU]
  obtain ⟨Z,hZU,H,hL⟩ := aux
  exact ⟨Z,hZU,H,hL⟩

#print axioms delete_present_conflicts
end
end OSP.Erdos827

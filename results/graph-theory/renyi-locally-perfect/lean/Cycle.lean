import Neighborhoods
open scoped BigOperators
namespace LocalRenyi
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cycle_packing (adj : ι → Finset ι) (next : ι ≃ ι)
    (rule : ∀ i j,j∈adj i↔j=next i ∨ j=next.symm i)
    (no1 : ∀ i,next i≠i) (no3 : ∀ i,next (next (next i))≠i) :
    (∀ i,PerfectOn adj (adj i)) ∧ Packing adj (fun _=>1/2) ∧
    ∀ a, Packing adj a → ∑ i,a i≤ (Fintype.card ι:ℝ)/2 := by
  have tf : ∀ i,∀ j∈adj i,∀ k∈adj i,j≠k → k∉adj j := by
    intro i j hj k hk hne hex
    rcases (rule i j).1 hj with rfl|rfl <;>
      rcases (rule i k).1 hk with rfl|rfl
    · exact hne rfl
    · rcases (rule (next i) (next.symm i)).1 hex with H|H
      · apply no3 i
        simpa using (congrArg next H).symm
      · simp only [Equiv.symm_apply_apply] at H
        exact no1 i (by simpa using (congrArg next H).symm)
    · rcases (rule (next.symm i) (next i)).1 hex with H|H
      · simp only [Equiv.apply_symm_apply] at H
        exact no1 i H
      · apply no3 i
        simpa using congrArg (fun j=>next (next j)) H
    · exact hne rfl
  refine ⟨triangle_free_locally_perfect adj tf,⟨fun _=>by norm_num,?_⟩,?_⟩
  · intro s hc
    have cap : s.card ≤ 2 := by
      by_contra! ht
      obtain ⟨i,hi⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
      let u := s.erase i
      have huc : 1 < u.card := by
        dsimp [u]; rw [Finset.card_erase_of_mem hi]; omega
      obtain ⟨j,hj,k,hk,hne⟩ := Finset.one_lt_card.1 huc
      have hb := Finset.mem_erase.1 hj
      have hd := Finset.mem_erase.1 hk
      exact tf i j (hc i hi j hb.2 hb.1.symm) k (hc i hi k hd.2 hd.1.symm)
        hne (hc j hb.2 k hd.2 hne)
    simpa [nsmul_eq_mul] using (show (s.card:ℝ)*(1/2:ℝ)≤1 by
      have H : (s.card:ℝ)≤2 := by exact_mod_cast cap
      linarith)
  · intro a ha
    have E (i : ι) : a i+a (next i)≤1 := by
      have cl : Clique adj {i,next i} := by
        intro j hj k hk h
        by_cases hj' : j=i
        · subst j
          exact (rule i k).2 (Or.inl (Finset.mem_singleton.1
            ((Finset.mem_insert.1 hk).resolve_left (Ne.symm h))))
        · have jj := Finset.mem_singleton.1 ((Finset.mem_insert.1 hj).resolve_left hj')
          by_cases hk' : k=i
          · subst k
            exact (rule j i).2 (Or.inr (by simp [jj]))
          · have kk := Finset.mem_singleton.1 ((Finset.mem_insert.1 hk).resolve_left hk')
            exact False.elim (h (jj.trans kk.symm))
      have T := ha.2 {i,next i} cl
      simpa [Finset.sum_insert, no1 i, Ne.symm (no1 i)] using T
    have H := Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>E i)
    rw [Finset.sum_add_distrib, Equiv.sum_comp next a] at H
    simp at H
    linarith
#print axioms cycle_packing
end LocalRenyi

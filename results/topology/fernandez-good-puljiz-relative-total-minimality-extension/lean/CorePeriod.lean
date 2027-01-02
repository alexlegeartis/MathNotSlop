import Periods
open Set TopologicalSpace Topology Function
namespace FGP
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
def core (f : X→X) := ⋂ n : ℕ, range (f^[n])
lemma iter_range_anti (f : X→X) : Antitone (fun n : ℕ=>range (f^[n])) := by
  apply antitone_nat_of_succ_le
  intro n
  rintro _ ⟨x,rfl⟩
  exact ⟨f x,(Function.iterate_succ_apply f n x).symm⟩
lemma core_nonempty {f : X→X} (hf : Continuous f) : (core f).Nonempty := by
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun n=>iter_range_anti f (Nat.le_succ n))
    (fun n=>range_nonempty _) (isCompact_range (hf.iterate 0)) (fun n=>(isCompact_range (hf.iterate n)).isClosed)
lemma core_compact {f : X→X} (hf : Continuous f) : IsCompact (core f) :=
  (isClosed_iInter fun n=>(isCompact_range (hf.iterate n)).isClosed).isCompact
lemma core_fixed {f : X→X} (hf : Continuous f) : f '' core f = core f := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    apply mem_iInter.mpr
    intro n; cases n with
    | zero=> exact ⟨f x,rfl⟩
    | succ n=>
      obtain ⟨y,hy⟩ := mem_iInter.mp hx n
      exact ⟨y,by rw [Function.iterate_succ_apply',hy]⟩
  · intro y hy
    let E : ℕ→Set X := fun n=>range (f^[n]) ∩ f⁻¹' {y}
    have he (n : ℕ) : (E n).Nonempty := by
      obtain ⟨x,hx⟩ := mem_iInter.mp hy (n+1)
      exact ⟨(f^[n]) x,mem_range_self _,by change f ((f^[n]) x)=y; rwa [← Function.iterate_succ_apply' f n x]⟩
    have hcl (n : ℕ) : IsClosed (E n) := (isCompact_range (hf.iterate n)).isClosed.inter (isClosed_singleton.preimage hf)
    have ha : Antitone E := fun n m h=>inter_subset_inter_left _ (iter_range_anti f h)
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed E (fun n=>ha (Nat.le_succ n)) he (hcl 0).isCompact hcl
    refine ⟨x,mem_iInter.mpr fun n=>(mem_iInter.mp hx n).1,?_⟩
    exact (mem_iInter.mp hx 0).2
theorem one_period {f : X→X} (hf : Continuous f) : 1∈PeriodSet f :=
  ⟨one_pos,core f,core_nonempty hf,core_compact hf,minimalPeriod_eq_one_iff_isFixedPt.mpr (core_fixed hf)⟩
end FGP

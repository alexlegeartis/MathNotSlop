import SupportHull
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex

namespace RH
open Set
open scoped BigOperators

/-- All convex combinations of n points of a compact set. -/
def combos {m:ℕ} (S:Set (H m)) (n:ℕ) : Set (H m) :=
  (fun p:(Fin n→H m)×(Fin n→ℝ)=>∑ i,p.2 i • p.1 i) ''
    ((Set.univ.pi (fun _=>S)) ×ˢ stdSimplex ℝ (Fin n))

lemma combos_compact {m:ℕ} {S:Set (H m)} (hS:IsCompact S) (n:ℕ) :
    IsCompact (combos S n):=by
  unfold combos
  exact ((isCompact_univ_pi (fun _=>hS)).prod (isCompact_stdSimplex ℝ _)).image (by fun_prop)

lemma combos_subset {m:ℕ} (S:Set (H m)) (n:ℕ) : combos S n⊆convexHull ℝ S:=by
  rintro x ⟨⟨z,w⟩,⟨hz,hw⟩,rfl⟩
  apply (convex_convexHull ℝ S).sum_mem
  · intro i hi
    exact hw.1 i
  · exact hw.2
  · intro i hi
    apply subset_convexHull
    exact Set.mem_univ_pi.mp hz i

/-- Carathéodory's theorem bounds the number of vertices required.
    Using a finite union of compact parameter images proves compactness
    of the ordinary Euclidean convex hull, not just its closure. -/
theorem compact_convexHull {m:ℕ} {S:Set (H m)} (hS:IsCompact S) :
    IsCompact (convexHull ℝ S):=by
  classical
  let N:=Module.finrank ℝ (H m)+2
  have E:convexHull ℝ S=⋃ n∈Finset.range N,combos S n:=by
    ext x
    constructor
    · intro hx
      obtain ⟨ι,hi,z,w,hz,haff,hw,hsum,hxsum⟩:=eq_pos_convex_span_of_mem_convexHull hx
      letI : Fintype ι := hi
      let n:=Fintype.card ι
      have hcard:n≤Module.finrank ℝ (H m)+1:=haff.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let E:ι≃Fin n:=Fintype.equivFin ι
      have hz': (fun i:Fin n=>z (E.symm i))∈Set.univ.pi (fun _=>S):=
        Set.mem_univ_pi.mpr (fun i=>hz ⟨E.symm i,rfl⟩)
      have hw':(fun i:Fin n=>w (E.symm i))∈stdSimplex ℝ (Fin n):=by
        refine ⟨fun i=>(hw (E.symm i)).le,?_⟩
        rw [E.symm.sum_comp,hsum]
      have hsum':(∑ i:Fin n,w (E.symm i) • z (E.symm i))=x:=by
        rw [←hxsum]
        exact E.symm.sum_comp (fun i=>w i • z i)
      have hmem:x∈combos S n:=⟨(fun i=>z (E.symm i),fun i=>w (E.symm i)),⟨hz',hw'⟩,hsum'⟩
      exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by unfold N;omega),hmem⟩⟩
    · intro hx
      obtain ⟨n,hn⟩:=mem_iUnion.mp hx
      obtain ⟨_,hn'⟩:=mem_iUnion.mp hn
      exact combos_subset S n hn'
  rw [E]
  exact (Finset.range N).isCompact_biUnion (fun n _=>combos_compact hS n)

theorem klein_convexHull {m:ℕ} {S:Set (H m)} (hS:IsCompact S) :
    kleinHull S=openBallK m∩convexHull ℝ S:=by
  rw [klein_closedConvexHull,(compact_convexHull hS).isClosed.closure_eq]

end RH

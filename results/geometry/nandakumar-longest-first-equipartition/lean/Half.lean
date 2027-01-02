import Geo
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
open Set
namespace GreedyCut
variable {A B K : Set Pt}
lemma clip_one (a : bodyR A) (k : Convex ℝ K) (cover : A ∪ B = K)
    (f : Pt →L[ℝ] ℝ) (u : ℝ) (ha : ∀ x ∈ interior A, f x < u)
    (hb : ∀ x ∈ interior B, u < f x) (b : bodyR B) :
    A = K ∩ {x | f x ≤ u} := by
  have ca := (a.2.1.closure_interior_eq_closure_of_nonempty_interior a.2.2).trans a.1.isClosed.closure_eq
  have cb := (b.2.1.closure_interior_eq_closure_of_nonempty_interior b.2.2).trans b.1.isClosed.closure_eq
  have la : A ⊆ {x | f x ≤ u} := by
    rw [← ca]
    exact closure_minimal (fun x hx => (ha x hx).le) (isClosed_Iic.preimage f.continuous)
  have lb : B ⊆ {x | u ≤ f x} := by
    rw [← cb]
    exact closure_minimal (fun x hx => (hb x hx).le) (isClosed_Ici.preimage f.continuous)
  have ak : A ⊆ K := by rw [← cover]; exact subset_union_left
  refine subset_antisymm (subset_inter ak la) ?_
  rintro x ⟨hx,hfx⟩
  change f x ≤ u at hfx
  obtain ⟨p,hp⟩ := a.2.2
  have sub : openSegment ℝ p x ⊆ A := by
    intro z hz
    have hK := k.segment_subset (ak (interior_subset hp)) hx (openSegment_subset_segment ℝ p x hz)
    rw [← cover] at hK
    apply Or.resolve_right hK
    intro hB
    have hz' : u ≤ f z := lb hB
    obtain ⟨c,d,hc,hd,he,rfl⟩ := hz
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hz'
    nlinarith [mul_lt_mul_of_pos_left (ha p hp) hc, mul_le_mul_of_nonneg_left hfx hd.le,
      congrArg (fun t : ℝ => t*u) he]
  exact closure_minimal sub a.1.isClosed (segment_subset_closure_openSegment (right_mem_segment ..))
lemma half_clips (a : bodyR A) (b : bodyR B) (k : Convex ℝ K)
    (cover : A ∪ B = K) (d : Disjoint (interior A) (interior B)) :
    ∃ (f : Pt →L[ℝ] ℝ) (u : ℝ), f ≠ 0 ∧ A = K ∩ {x | f x ≤ u} ∧ B = K ∩ {x | u ≤ f x} := by
  obtain ⟨f,u,ha,hb⟩ := geometric_hahn_banach_open_open a.2.1.interior isOpen_interior
    b.2.1.interior isOpen_interior d
  refine ⟨f,u,?_,clip_one a k cover f u ha hb b,?_⟩
  · obtain ⟨p,hp⟩ := a.2.2
    obtain ⟨q,hq⟩ := b.2.2
    intro e
    simpa [e] using (ha p hp).trans (hb q hq)
  · have r := clip_one b k ((union_comm _ _).trans cover) (-f) (-u)
      (fun x hx => neg_lt_neg (hb x hx)) (fun x hx => neg_lt_neg (ha x hx)) a
    simpa using r
end GreedyCut

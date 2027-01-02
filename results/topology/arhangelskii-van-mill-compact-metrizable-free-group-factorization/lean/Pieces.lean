import Families
import UnionZD
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.UniformSpace.Uniformizable
open Set TopologicalSpace FreeGroup
open scoped Pointwise
namespace AVM
noncomputable section
abbrev Cantor := ℕ → Bool
variable {X G : Type*}
def length (w : FreeGroup X) : ℕ := by classical exact w.toWord.length
lemma length_one : length (1 : FreeGroup X)=0 := by classical simp [length]
lemma length_double (a b : X) : length (FreeGroup.of a*FreeGroup.of b)=2 := by
  classical
  unfold length
  rw [FreeGroup.of,FreeGroup.of,FreeGroup.mul_mk,FreeGroup.toWord_mk]
  have h : FreeGroup.IsReduced ([(a,true),(b,true)] : List (X×Bool)) := by
    rw [FreeGroup.isReduced_cons_cons]; exact ⟨fun _=>rfl,FreeGroup.IsReduced.singleton⟩
  rw [show ([(a,true)] ++ [(b,true)] : List (X×Bool)) = [(a,true),(b,true)] by rfl,h.reduce_eq]
  rfl
lemma cantor_exists [MetricSpace X] [CompactSpace X] (hunc : ¬ Countable X) :
    ∃ c : Cantor → X, Continuous c ∧ Function.Injective c := by
  obtain ⟨c,_,hc,hi⟩ := (isClosed_univ : IsClosed (univ : Set X)).exists_nat_bool_injection_of_not_countable (fun h => hunc (Set.countable_univ_iff.mp h))
  exact ⟨c,hc,hi⟩
/-- Either empty, or a continuous one-to-one image of Cantor space. -/
def CantorPiece [TopologicalSpace G] (S : Set G) : Prop :=
  S=∅ ∨ ∃ f : Cantor → G, Continuous f ∧ Function.Injective f ∧ range f=S
lemma piece_compact [TopologicalSpace G] {S : Set G} (h : CantorPiece S) : IsCompact S := by
  rcases h with rfl|⟨f,hf,_,rfl⟩
  · exact isCompact_empty
  · exact isCompact_range hf
lemma piece_zd [TopologicalSpace G] [T2Space G] {S : Set G} (h : CantorPiece S) : ZD S := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (piece_compact h)
  haveI : TotallyDisconnectedSpace S := by
    rcases h with rfl|⟨f,hf,hi,rfl⟩
    · infer_instance
    · exact totallyDisconnectedSpace_subtype_iff.mpr ((hf.isClosedEmbedding hi).isEmbedding.isTotallyDisconnected_range.mpr inferInstance)
  exact isTopologicalBasis_isClopen
variable [MetricSpace X] [CompactSpace X] [TopologicalSpace (FreeGroup X)] [IsTopologicalGroup (FreeGroup X)]
def markers (a b : X) (c : Cantor → X) : Set (FreeGroup X) :=
  range (fun q => FreeGroup.of a * FreeGroup.of (c q)) ∪
  range (fun q => FreeGroup.of b * FreeGroup.of (c q))
lemma markers_compact (ho : Continuous (FreeGroup.of : X→FreeGroup X))
    (a b : X) (c : Cantor→X) (hc : Continuous c) : IsCompact (markers a b c) :=
  (isCompact_range (continuous_const.mul (ho.comp hc))).union
  (isCompact_range (continuous_const.mul (ho.comp hc)))
lemma markers_len (a b : X) (c : Cantor→X) {w : FreeGroup X} (hw : w∈markers a b c) : length w≤2 := by
  rcases hw with ⟨q,rfl⟩|⟨q,rfl⟩ <;> rw [length_double]
lemma mem_markers (a b : X) (c : Cantor→X) (e : Bool) (q : Cantor) :
    FreeGroup.of (if e then a else b)*FreeGroup.of (c q) ∈ markers a b c := by
  cases e
  · exact Or.inr ⟨q,rfl⟩
  · exact Or.inl ⟨q,rfl⟩
/-- A compact cancellation-free family is moved to one Cantor piece. -/
lemma make_piece (ho : Continuous (FreeGroup.of : X→FreeGroup X))
    (a b : X) (c : Cantor→X) (hc : Continuous c) (hi : Function.Injective c)
    {n : ℕ} (s : Fin n→Bool) (e : Bool) (D : Set (Fin n→X))
    (hD : IsCompact D) (hs : D⊆Good s (if e then a else b)) :
    ∃ S : Set (FreeGroup X), CantorPiece S ∧ ∀ x∈D, word s x∈markers a b c*S := by
  classical
  by_cases hne : D.Nonempty
  · letI : Nonempty D := hne.to_subtype
    letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
    obtain ⟨q,hq,hqs⟩ := exists_nat_bool_continuous_surjective_of_compact D
    let t := if e then a else b
    let f : Cantor → FreeGroup X := fun z => (FreeGroup.of (c z))⁻¹*(FreeGroup.of t)⁻¹*word s (q z).val
    have hf : Continuous f := ((ho.comp hc).inv.mul continuous_const).mul
      ((word_cont ho s).comp (continuous_subtype_val.comp hq))
    have hfi : Function.Injective f := by
      intro u v huv
      have H := congrArg (fun w : FreeGroup X => w.toWord) huv
      change ((FreeGroup.of (c u))⁻¹*(FreeGroup.of t)⁻¹*word s (q u).val).toWord =
        ((FreeGroup.of (c v))⁻¹*(FreeGroup.of t)⁻¹*word s (q v).val).toWord at H
      rw [mark_twice_word s t _ _ (hs (q u).2),mark_twice_word s t _ _ (hs (q v).2)] at H
      exact hi (congrArg Prod.fst (List.cons.inj H).1)
    refine ⟨range f,Or.inr ⟨f,hf,hfi,rfl⟩,?_⟩
    intro x hx
    obtain ⟨z,hz⟩ := hqs ⟨x,hx⟩
    refine ⟨FreeGroup.of t*FreeGroup.of (c z),mem_markers a b c e z,f z,mem_range_self z,?_⟩
    unfold f
    rw [hz]
    simp [mul_assoc]
  · refine ⟨∅,Or.inl rfl,?_⟩
    intro x hx; exact (hne ⟨x,hx⟩).elim
end
end AVM

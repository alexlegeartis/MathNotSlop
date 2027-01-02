import Pieces
import Small
import Mathlib.Topology.Metrizable.Uniformity
open Set TopologicalSpace FreeGroup
open scoped Pointwise
namespace AVM
noncomputable section
variable {G : Type*} [TopologicalSpace G]
lemma piece_preimage {S Y : Set G} (h : CantorPiece S) (hs : S⊆Y) :
    CantorPiece (Subtype.val ⁻¹' S : Set Y) := by
  rcases h with rfl|⟨f,hf,hi,rfl⟩
  · exact Or.inl (preimage_empty)
  · let g : Cantor → Y := fun z => ⟨f z,hs (mem_range_self z)⟩
    have hg : Continuous g := hf.subtype_mk _
    have hgi : Function.Injective g := fun a b hab => hi (congrArg Subtype.val hab)
    refine Or.inr ⟨g,hg,hgi,?_⟩
    ext y; constructor
    · rintro ⟨z,rfl⟩; exact mem_range_self z
    · rintro ⟨z,hz⟩; exact ⟨z,Subtype.ext hz⟩
lemma pieces_union [T2Space G] [RegularSpace G] {ι : Type*} [Countable ι] [Nonempty ι]
    (S : ι → Set G) (h : ∀ i, CantorPiece (S i)) :
    IsSigmaCompact (⋃ i,S i) ∧ ZD (⋃ i,S i) := by
  let Y := ⋃ i,S i
  have hy : IsSigmaCompact Y := isSigmaCompact_iUnion_of_isCompact S (fun i=>piece_compact (h i))
  letI : SigmaCompactSpace Y := isSigmaCompact_iff_sigmaCompactSpace.mp hy
  letI : NormalSpace Y := inferInstance
  obtain ⟨f,hf⟩ := exists_surjective_nat ι
  let A : ℕ → Set Y := fun j=>Subtype.val ⁻¹' S (f j)
  have ha (j : ℕ) : CantorPiece (A j) := piece_preimage (h (f j)) (subset_iUnion S (f j))
  have hcov : ⋃ j,A j=univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨i,hi⟩ := mem_iUnion.mp y.2
    obtain ⟨j,rfl⟩ := hf i
    exact mem_iUnion.mpr ⟨j,hi⟩
  exact ⟨hy,union_zd A (fun j=>piece_compact (ha j)) (fun j=>piece_zd (ha j)) hcov⟩
variable {X : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace (FreeGroup X)]
    [IsTopologicalGroup (FreeGroup X)] [T2Space (FreeGroup X)]
abbrev Index := Σ n : ℕ, (Fin n→Bool) × Bool × ℕ
lemma compact_families (a b : X) :
    ∃ D : ∀ n : ℕ, (Fin n→Bool) → Bool → ℕ → Set (Fin n→X),
      (∀ n s e k, IsCompact (D n s e k)) ∧
      (∀ n s e, ⋃ k,D n s e k=Good s (if e then a else b)) := by
  choose D hc hu using fun (n : ℕ) (s : Fin n→Bool) (e : Bool) => good_sigma s (if e then a else b)
  exact ⟨D,hc,hu⟩
lemma factor_countable (hx : Countable X) :
    ∃ K Y : Set (FreeGroup X), IsCompact K ∧ IsSigmaCompact Y ∧ ZD Y ∧
      (∀ w∈K,length w≤2) ∧ K*Y=univ := by
  letI : Countable X := hx
  letI : Countable (FreeGroup X) := SmallWords.small
  letI : UniformSpace (FreeGroup X) := IsTopologicalGroup.rightUniformSpace (FreeGroup X)
  letI : CompletelyRegularSpace (FreeGroup X) := inferInstance
  refine ⟨{1},univ,isCompact_singleton,SmallWords.sigma _,SmallWords.clopen_basis _,?_,?_⟩
  · intro w hw; have he : w=1 := hw; rw [he,length_one]; omega
  · ext w; constructor
    · intro _; trivial
    · intro _; exact ⟨1,by simp,w,mem_univ _,one_mul _⟩
lemma factor_uncountable (ho : Continuous (FreeGroup.of : X→FreeGroup X)) (hx : ¬ Countable X) :
    ∃ K Y : Set (FreeGroup X), IsCompact K ∧ IsSigmaCompact Y ∧ ZD Y ∧
      (∀ w∈K,length w≤2) ∧ K*Y=univ := by
  classical
  letI : UniformSpace (FreeGroup X) := IsTopologicalGroup.rightUniformSpace (FreeGroup X)
  letI : CompletelyRegularSpace (FreeGroup X) := inferInstance
  have hn : Nontrivial X := by
    rcases subsingleton_or_nontrivial X with hs|hn
    · exact (hx inferInstance).elim
    · exact hn
  obtain ⟨a,b,hab⟩ := exists_pair_ne X
  obtain ⟨c,hc,hi⟩ := cantor_exists hx
  obtain ⟨D,hD,hU⟩ := compact_families a b
  have hsub (n : ℕ) (s : Fin n→Bool) (e : Bool) (k : ℕ) : D n s e k⊆Good s (if e then a else b) := by
    rw [← hU n s e]; exact subset_iUnion (D n s e) k
  let K := markers a b c
  have H (i : Index) : ∃ S : Set (FreeGroup X), CantorPiece S ∧
      ∀ x∈D i.1 i.2.1 i.2.2.1 i.2.2.2, word i.2.1 x∈K*S :=
    make_piece ho a b c hc hi i.2.1 i.2.2.1 _ (hD _ _ _ _) (hsub _ _ _ _)
  choose S hS hM using H
  let Y := ⋃ i,S i
  letI : Nonempty Index := ⟨⟨0,fun _=>false,false,0⟩⟩
  obtain ⟨hy,hz⟩ := pieces_union S hS
  refine ⟨K,Y,markers_compact ho a b c hc,hy,hz,fun w=>markers_len a b c,?_⟩
  apply eq_univ_of_forall
  intro w
  obtain ⟨n,s,x,e,hx',rfl⟩ := good_cover a b hab w
  rw [← hU n s e] at hx'
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx'
  obtain ⟨u,hu,v,hv,he⟩ := hM (⟨n,s,e,k⟩ : Index) x hk
  exact ⟨u,hu,v,mem_iUnion.mpr ⟨⟨n,s,e,k⟩,hv⟩,he⟩
/-- The factorisation holds for every Hausdorff group topology on the abstract free group
making the generator map continuous, and hence for the Markov topology. -/
theorem factorization (ho : Continuous (FreeGroup.of : X→FreeGroup X)) :
    ∃ K Y : Set (FreeGroup X), IsCompact K ∧ IsSigmaCompact Y ∧ ZD Y ∧
      (∀ w∈K,length w≤2) ∧ K*Y=univ := by
  by_cases hx : Countable X
  · exact factor_countable hx
  · exact factor_uncountable ho hx
end
end AVM

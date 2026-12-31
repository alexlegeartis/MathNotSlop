import Table
import Connected

noncomputable section
open Finset
open scoped BigOperators
namespace StrausWilf

/-- Standard uniform-product cylinder count, a prior finite-probability
fact independent of associative triples: each assignment on distinct
cells has probability |A|^{-number of cells}. -/
def UniformCylinderLaw : Prop := ∀ (I A:Type) [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
    (S:Finset I) (v:I→A),
    expect (fun f:I→A=>if ∀ i∈S,f i=v i then 1 else 0) =
      (1/(Fintype.card A:ℝ))^S.card

variable {n:ℕ} {I:Type*} [DecidableEq I] [Fintype I]
def CompatibleOn (m:I→Motif n) (S:Finset I):Prop :=
  ∀ i∈S,∀ j∈S,∀ p q:Fin 4,
    input (req (m i) p)=input (req (m j) q) →
    output (req (m i) p)=output (req (m j) q)
def allCells (m:I→Motif n)(S:Finset I):Finset (Cell (Fin n)) :=
  S.biUnion (cells ∘ m)

def blockMom (m:I→Motif n) (S:Finset I):ℝ :=
  expect (fun f:Table n=>∏ i∈S,ind (m i) f)

lemma product_indicator (m:I→Motif n) (S:Finset I) (f:Table n):
    (∏ i∈S,ind (m i) f)=(if ∀ i∈S,realizes f (m i) then 1 else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha,ih]
    simp only [mem_insert,forall_eq_or_imp,ind]
    by_cases h:realizes f (m a) <;> by_cases hs:∀ i∈S,realizes f (m i) <;> simp [h,hs]

lemma realizes_compat (m:I→Motif n)(S:Finset I)(f:Table n)
    (h:∀ i∈S,realizes f (m i)):CompatibleOn m S := by
  intro i hi j hj p q hpq
  rw [←h i hi p,←h j hj q,hpq]

lemma allCells_mem (m:I→Motif n)(S:Finset I)(c:Cell (Fin n)) :
    c∈allCells m S ↔ ∃ i∈S,∃ p:Fin 4,input (req (m i) p)=c := by
  simp [allCells,cells,mem_biUnion,Function.comp_def]

lemma compatible_values (n:ℕ)(hn:0<n)(m:I→Motif n)(S:Finset I)(hc:CompatibleOn m S) :
    ∃ v:Cell (Fin n)→Fin n, ∀ i∈S, ∀ p:Fin 4,v (input (req (m i) p))=output (req (m i) p) := by
  classical
  let v : Cell (Fin n)→Fin n := fun c =>
    if h:c∈allCells m S then
      output (req (m (Classical.choose ((allCells_mem m S c).mp h)))
        (Classical.choose (Classical.choose_spec ((allCells_mem m S c).mp h)).2))
    else ⟨0,hn⟩
  refine ⟨v,?_⟩
  intro i hi p
  let c:=input (req (m i) p)
  have he:c∈allCells m S:=(allCells_mem m S c).mpr ⟨i,hi,p,rfl⟩
  let j:=Classical.choose ((allCells_mem m S c).mp he)
  have hj:=Classical.choose_spec ((allCells_mem m S c).mp he)
  let q:=Classical.choose hj.2
  have hq:=Classical.choose_spec hj.2
  change v c=_
  unfold v
  rw [dif_pos he]
  exact hc j hj.1 i hi q p hq

lemma cylinder_iff (m:I→Motif n)(S:Finset I)(v:Cell (Fin n)→Fin n)
    (hv:∀ i∈S,∀ p:Fin 4,v (input (req (m i) p))=output (req (m i) p))
    (f:Table n):
    (∀ i∈S,realizes f (m i)) ↔ ∀ c∈allCells m S,f c=v c := by
  constructor
  · intro h c hc
    obtain ⟨i,hi,p,rfl⟩:=(allCells_mem m S c).mp hc
    exact (h i hi p).trans (hv i hi p).symm
  · intro h i hi p
    have hc:= (allCells_mem m S (input (req (m i) p))).mpr ⟨i,hi,p,rfl⟩
    exact (h _ hc).trans (hv i hi p)

theorem block_moment_compatible (law:UniformCylinderLaw)(hn:0<n)
    (m:I→Motif n)(S:Finset I)(hc:CompatibleOn m S) :
    blockMom m S=(1/(n:ℝ))^(allCells m S).card := by
  classical
  obtain ⟨v,hv⟩:=compatible_values n hn m S hc
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  unfold blockMom
  rw [expect_congr (fun f=>product_indicator m S f)]
  have he : expect (fun f:Table n=>if ∀ i∈S,realizes f (m i) then 1 else 0) =
      expect (fun f:Table n=>if ∀ c∈allCells m S,f c=v c then 1 else 0) := by
    apply expect_congr
    intro f
    simp only [cylinder_iff m S v hv f]
  rw [he]
  simpa only [Fintype.card_fin] using law (Cell (Fin n)) (Fin n) (allCells m S) v

theorem block_moment_incompatible (m:I→Motif n)(S:Finset I)(hc:¬CompatibleOn m S):
    blockMom m S=0 := by
  classical
  unfold blockMom
  rw [expect_congr (fun f=>product_indicator m S f)]
  rw [expect_congr (fun f=>if_neg (fun h=>hc (realizes_compat m S f h)))]
  exact expect_zero

lemma allCells_union (m:I→Motif n)(S T:Finset I) :
    allCells m (S∪T)=allCells m S∪allCells m T := by
  ext c
  simp only [allCells_mem,mem_union]
  constructor
  · rintro ⟨i,hi,p,hp⟩
    rcases hi with hi|hi
    · exact Or.inl ⟨i,hi,p,hp⟩
    · exact Or.inr ⟨i,hi,p,hp⟩
  · rintro (⟨i,hi,p,hp⟩|⟨i,hi,p,hp⟩)
    · exact ⟨i,Or.inl hi,p,hp⟩
    · exact ⟨i,Or.inr hi,p,hp⟩

lemma compatible_mono (m:I→Motif n){S T:Finset I}(h:S⊆T)(hc:CompatibleOn m T):CompatibleOn m S :=
  fun i hi j hj p q hq=>hc i (h hi) j (h hj) p q hq

lemma union_compatible (m:I→Motif n)(S T:Finset I)
    (hsep:Disjoint (allCells m S) (allCells m T))
    (hs:CompatibleOn m S)(ht:CompatibleOn m T):CompatibleOn m (S∪T) := by
  intro i hi j hj p q hp
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact hs i hi j hj p q hp
  · exfalso
    exact (disjoint_left.mp hsep) ((allCells_mem m S _).mpr ⟨i,hi,p,rfl⟩)
      ((allCells_mem m T _).mpr ⟨j,hj,q,hp.symm⟩)
  · exfalso
    exact (disjoint_left.mp hsep) ((allCells_mem m S _).mpr ⟨j,hj,q,rfl⟩)
      ((allCells_mem m T _).mpr ⟨i,hi,p,hp⟩)
  · exact ht i hi j hj p q hp

theorem block_moment_factor (law:UniformCylinderLaw)(hn:0<n)(m:I→Motif n)(S T:Finset I)
    (hsep:Disjoint (allCells m S) (allCells m T)):
    blockMom m (S∪T)=blockMom m S*blockMom m T := by
  classical
  by_cases hs:CompatibleOn m S
  · by_cases ht:CompatibleOn m T
    · rw [block_moment_compatible law hn _ _ (union_compatible m S T hsep hs ht),
        block_moment_compatible law hn _ _ hs,block_moment_compatible law hn _ _ ht,
        allCells_union,card_union_of_disjoint hsep,pow_add]
    · rw [block_moment_incompatible m T ht,mul_zero,
        block_moment_incompatible m (S∪T) (fun h=>ht (compatible_mono m subset_union_right h))]
  · rw [block_moment_incompatible m S hs,zero_mul,
      block_moment_incompatible m (S∪T) (fun h=>hs (compatible_mono m subset_union_left h))]

lemma separated_cells (m:I→Motif n)(S T:Finset I)
    (h:∀ i∈S,∀ j∈T,¬Share m i j):Disjoint (allCells m S) (allCells m T) := by
  rw [disjoint_left]
  intro c hc hd
  obtain ⟨i,hi,p,hp⟩:=(allCells_mem m S c).mp hc
  obtain ⟨j,hj,q,hq⟩:=(allCells_mem m T c).mp hd
  exact h i hi j hj ⟨p,q,hp.trans hq.symm⟩

#print axioms block_moment_compatible
#print axioms block_moment_factor
end StrausWilf

import Pattern
import Mathlib.Data.Finset.Max

noncomputable section
open Finset
namespace StrausWilf
variable {A B I:Type*} [DecidableEq A] [DecidableEq B] [DecidableEq I] [Fintype I]

def Share (m:I→Fin 6→A) (i j:I) : Prop :=
  ∃ p q:Fin 4,input (req (m i) p)=input (req (m j) q)

def Connected (m:I→Fin 6→A) : Prop :=
  ∀ S:Finset I,S.Nonempty→S≠univ→∃ i∈S,∃ j∉S,Share m i j

def BlockCompatible (m:I→Fin 6→A) (b:I→B):Prop :=
  ∀ i j:I, b i=b j → ∀ p q:Fin 4,
    input (req (m i) p)=input (req (m j) q) →
    output (req (m i) p)=output (req (m j) q)

def tagCells (m:I→Fin 6→A) (b:I→B) (i:I):Finset (B×Cell A) :=
  (cells (m i)).image (fun c=>(b i,c))

def allLabels (m:I→Fin 6→A) (S:Finset I):Finset A := S.biUnion (labels ∘ m)
def allTagged (m:I→Fin 6→A) (b:I→B) (S:Finset I):Finset (B×Cell A) := S.biUnion (tagCells m b)
def repeated (m:I→Fin 6→A) (b:I→B) (S:Finset I) (i:I):Finset (Fin 4) :=
  univ.filter (fun p=>(b i,input (req (m i) p))∈allTagged m b S)

lemma tag_card (m:I→Fin 6→A) (b:I→B) (i:I) :
    (tagCells m b i).card=(cells (m i)).card := by
  unfold tagCells
  exact card_image_of_injective _ (fun x y h=>congrArg Prod.snd h)

lemma repeated_tag (m:I→Fin 6→A) (b:I→B) (S:Finset I) (i:I) :
    ((chosenCells (m i) (repeated m b S i)).image (fun c=>(b i,c))) =
       tagCells m b i ∩ allTagged m b S := by
  ext z
  constructor
  · intro hz
    obtain ⟨c,hc,rfl⟩:=mem_image.mp hz
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hc
    exact mem_inter.mpr ⟨mem_image.mpr ⟨_,mem_image.mpr ⟨p,mem_univ _,rfl⟩,rfl⟩,(mem_filter.mp hp).2⟩
  · intro hz
    obtain ⟨hzCell,hs⟩:=mem_inter.mp hz
    change z∈(cells (m i)).image (fun c=>(b i,c)) at hzCell
    obtain ⟨c,hcIn,heq⟩:=mem_image.mp hzCell
    change c∈univ.image (input ∘ req (m i)) at hcIn
    obtain ⟨p,hp,hpc⟩:=mem_image.mp hcIn
    subst z
    subst c
    exact mem_image.mpr ⟨_,mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩,rfl⟩

lemma repeated_card (m:I→Fin 6→A) (b:I→B) (S:Finset I) (i:I) :
    (chosenCells (m i) (repeated m b S i)).card =
      (tagCells m b i ∩ allTagged m b S).card := by
  rw [←repeated_tag]
  symm
  exact card_image_of_injective _ (fun x y h=>congrArg Prod.snd h)

lemma reqLabels_sub (m:Fin 6→A) (i:Fin 4) :
    reqLabels (req m i)⊆labels m := by
  have H:=cover_sub m {i}
  simpa [cover] using H

lemma req_eq_of_input_output {q s:Req A} (h:input q=input s) (h':output q=output s) :
    q=s := by
  rcases q with ⟨a,b,c⟩
  rcases s with ⟨x,y,z⟩
  simp [input,output] at h h'
  rcases h with ⟨rfl,rfl⟩
  subst z
  rfl

lemma repeated_cover (m:I→Fin 6→A) (b:I→B) (S:Finset I) (i:I)
    (hc:BlockCompatible m b) : cover (m i) (repeated m b S i) ⊆ allLabels m S := by
  intro x hx
  obtain ⟨p,hp,hx⟩:=mem_biUnion.mp hx
  have hp':(b i,input (req (m i) p))∈allTagged m b S:=(mem_filter.mp hp).2
  obtain ⟨j,hj,hc'⟩:=mem_biUnion.mp hp'
  obtain ⟨c,hc',he⟩:=mem_image.mp hc'
  obtain ⟨q,hq,rfl⟩:=mem_image.mp hc'
  have hb:b i=b j:=(congrArg Prod.fst he).symm
  have hin:input (req (m i) p)=input (req (m j) q):=(congrArg Prod.snd he).symm
  have hr:req (m i) p=req (m j) q:=req_eq_of_input_output hin (hc i j hb p q hin)
  change x∈reqLabels (req (m i) p) at hx
  rw [hr] at hx
  exact mem_biUnion.mpr ⟨j,hj,reqLabels_sub (m j) q hx⟩

lemma shared_input (m:I→Fin 6→A) (S:Finset I) {i j:I} (hi:i∈S) (hs:Share m i j):
    ∃ p:Fin 4,inputLabels (input (req (m j) p))⊆allLabels m S := by
  obtain ⟨q,p,hqp⟩:=hs
  refine ⟨p,?_⟩
  intro x hx
  rw [←hqp] at hx
  exact mem_biUnion.mpr ⟨i,hi,input_sub (m i) q hx⟩

/-- Adding an adjacent motif adds no more labels than tagged cells. A
tag is its actual partition block; repeated cells in different blocks
are not identified in the probability exponent. -/
theorem insert_budget (m:I→Fin 6→A) (b:I→B) (S:Finset I) (j:I)
    (hc:BlockCompatible m b) (hshare:∃ i∈S,Share m i j):
    (allLabels m (insert j S)).card+(allTagged m b S).card ≤
    (allTagged m b (insert j S)).card+(allLabels m S).card := by
  have hm:Compatible (m j):=fun p q h=>hc j j rfl p q h
  obtain ⟨hv,hs,hi⟩:=motif_bounds (m j) hm
  let R:=repeated m b S j
  have hbase : (labels (m j)).card + (tagCells m b j ∩ allTagged m b S).card ≤
      (tagCells m b j).card+(labels (m j) ∩ allLabels m S).card := by
    by_cases hR:R.Nonempty
    · have hcov : cover (m j) R⊆labels (m j) ∩ allLabels m S :=
        subset_inter (cover_sub _ _) (repeated_cover m b S j hc)
      have hh:=hs R hR
      rw [repeated_card] at hh
      rw [tag_card]
      exact hh.trans (Nat.add_le_add_left (card_le_card hcov) _)
    · have hR0:R=∅:=not_nonempty_iff_eq_empty.mp hR
      have hI:(tagCells m b j ∩ allTagged m b S).card=0:=by
        rw [←repeated_card]; change (chosenCells (m j) R).card=0; simp [hR0,chosenCells]
      obtain ⟨i,hiS,hij⟩:=hshare
      obtain ⟨p,hsub⟩:=shared_input m S hiS hij
      have hh : inputLabels (input (req (m j) p))⊆labels (m j) ∩ allLabels m S :=
        subset_inter (input_sub _ _) hsub
      rw [hI,tag_card,Nat.add_zero]
      exact (hi p).trans (Nat.add_le_add_left (card_le_card hh) _)
  have hL : allLabels m (insert j S)=labels (m j) ∪ allLabels m S := by
    simp [allLabels,biUnion_insert]
  have hC : allTagged m b (insert j S)=tagCells m b j ∪ allTagged m b S := by
    simp [allTagged,biUnion_insert]
  rw [hL,hC]
  have h1:=card_union_add_card_inter (labels (m j)) (allLabels m S)
  have h2:=card_union_add_card_inter (tagCells m b j) (allTagged m b S)
  omega

/-- Full connected exponent V − D ≤ 2. Finite growth from a singleton,
using a maximal good prefix; no assumed ordering/decomposition lemma. -/
theorem connected_budget [Nonempty I] (m:I→Fin 6→A) (b:I→B)
    (hc:BlockCompatible m b) (hcon:Connected m) :
    (allLabels m univ).card ≤ (allTagged m b univ).card+2 := by
  classical
  let good:Finset (Finset I):=univ.filter (fun S=>S.Nonempty ∧
    (allLabels m S).card≤(allTagged m b S).card+2)
  have hgood:good.Nonempty:=by
    let i:I:=Classical.choice inferInstance
    have hm:Compatible (m i):=fun p q h=>hc i i rfl p q h
    have hh:=(motif_bounds (m i) hm).1
    refine ⟨{i},mem_filter.mpr ⟨mem_univ _,singleton_nonempty _,?_⟩⟩
    simpa [allLabels,allTagged,tag_card] using hh
  obtain ⟨S,hS,hmax⟩:=exists_max_image good Finset.card hgood
  obtain ⟨_,hnon,hineq⟩:=mem_filter.mp hS
  by_cases hEq:S=univ
  · rwa [←hEq]
  obtain ⟨i,hi,j,hj,hshare⟩:=hcon S hnon hEq
  have hbudget:=insert_budget m b S j hc ⟨i,hi,hshare⟩
  have hmem:insert j S∈good:=mem_filter.mpr ⟨mem_univ _,⟨j,mem_insert_self _ _⟩,by omega⟩
  have hle:=hmax (insert j S) hmem
  rw [card_insert_of_notMem hj] at hle
  omega
#print axioms connected_budget
end StrausWilf

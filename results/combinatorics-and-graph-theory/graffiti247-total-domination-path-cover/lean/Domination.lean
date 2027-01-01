import Models
import Parameters
open Finset
namespace Graffiti247
noncomputable section
variable {b n s:ℕ} (M:Model n s)

def sampleSet (f:Fin b→Fin n) : Finset (V b n s) := univ.image (fun i=>Sum.inr (i,f i))
def hubSet (b n s:ℕ) : Finset (V b n s) := univ.map hubEmb

def selectedSet (f:Fin b→Fin n) : Finset (V b n s) := hubSet b n s ∪ sampleSet f

lemma sample_card (f:Fin b→Fin n) : (sampleSet (s:=s) f).card=b:=by
  unfold sampleSet
  rw [card_image_of_injective]
  · simp
  · intro i j h; exact congrArg Prod.fst (Sum.inr.inj h)
lemma hub_card : (hubSet b n s).card=s:=by simp [hubSet]
lemma sample_in (f:Fin b→Fin n) (i:Fin b) : Sum.inr (i,f i)∈sampleSet (s:=s) f:=mem_image.mpr ⟨i,mem_univ _,rfl⟩
lemma hub_in (j:Fin s) : Sum.inl j∈hubSet b n s:=mem_map.mpr ⟨j,mem_univ _,rfl⟩
lemma hub_not_sample (f:Fin b→Fin n) (j:Fin s) : Sum.inl j∉sampleSet (s:=s) f:=by
  intro h; obtain ⟨i,_,hi⟩:=mem_image.mp h; exact Sum.inr_ne_inl hi
lemma selected_card (f:Fin b→Fin n) : (selectedSet (s:=s) f).card=s+b:=by
  have h:Disjoint (hubSet b n s) (sampleSet f):=by
    rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp hv
    exact hub_not_sample f j hw
  rw [selectedSet,Finset.card_union_of_disjoint h,hub_card,sample_card]

/-- If the chosen label in each block is designated and all ports are
represented, the cut plus these sampled vertices totally dominates. -/
theorem selected_dominates (f:Fin b→Fin n) (hf:∀ i,M.port (f i)≠none)
    (hsurj:∀ j:Fin s,∃ i:Fin b,M.port (f i)=some j) : TotDom (M.graph b) (selectedSet f) := by
  intro v
  cases v with
  | inl j =>
    obtain ⟨i,hi⟩:=hsurj j
    exact ⟨Sum.inr (i,f i),mem_union_right _ (sample_in f i),(M.adj_hub_block j i (f i)).2 hi⟩
  | inr v =>
    rcases v with ⟨i,x⟩
    cases hp:M.port x with
    | some j => exact ⟨Sum.inl j,mem_union_left _ (hub_in j),(M.adj_block_hub j i x).2 hp⟩
    | none =>
      have hx:x≠f i:=by intro h; exact hf i (h ▸ hp)
      have hm:M.mate x=x:=by by_contra h; exact ((M.designated x).mpr h) hp
      refine ⟨Sum.inr (i,f i),mem_union_right _ (sample_in f i),?_⟩
      exact (M.adj_blocks i i x (f i)).2 ⟨rfl,hx,by rwa [hm]⟩

/-- A non-designated vertex in a block forces a selected vertex in that block. -/
lemma block_hit {D:Finset (V b n s)} (hD:TotDom (M.graph b) D) {x:Fin n} (hx:M.port x=none) :
  ∀ i:Fin b,∃ y:Fin n,Sum.inr (i,y)∈D := by
  intro i
  obtain ⟨v,hv,he⟩:=hD (.inr (i,x))
  cases v with
  | inl j => simp [hx] at he
  | inr v =>
    rcases v with ⟨j,y⟩
    have h: i=j := ((M.adj_blocks i j x y).1 he).1
    subst j
    exact ⟨y,hv⟩

lemma sample_subset {D:Finset (V b n s)} {f:Fin b→Fin n} (h:∀ i,Sum.inr (i,f i)∈D) : sampleSet (s:=s) f⊆D := by
  intro v hv; obtain ⟨i,_,rfl⟩:=mem_image.mp hv; exact h i

lemma disjoint_samples {f g:Fin b→Fin n} (hne:∀ i,f i≠g i) :
    Disjoint (sampleSet (s:=s) f) (sampleSet (s:=s) g) := by
  rw [Finset.disjoint_left]
  intro v hf hg
  obtain ⟨i,_,rfl⟩:=mem_image.mp hf
  obtain ⟨j,_,hj⟩:=mem_image.mp hg
  have h:=Sum.inr.inj hj
  have H:j=i:=congrArg Prod.fst h
  subst j
  exact hne i (congrArg Prod.snd h).symm

/-- First-family lower bound for all total dominating sets. The single hub
present gives b+1 distinct selected vertices. If omitted, each selected
block witness needs a second selected vertex in the same block. -/
theorem first_dom_lower {n b:ℕ} (hn:3≤n) (hb:0<b) {D:Finset (V b n 1)}
    (hD:TotDom ((firstModel (by omega:2≤n)).graph b) D) : b+1≤D.card := by
  let hn2:2≤n:=by omega
  let M:=firstModel hn2
  have hport:M.port (twoV hn)=none:=first_port_other hn2 (two_ne_zero hn) (two_ne_one hn)
  change TotDom (M.graph b) D at hD
  choose f hf using block_hit M hD hport
  by_cases h : (Sum.inl 0:V b n 1)∈D
  · have H: insert (Sum.inl 0) (sampleSet f)⊆D:=by
      exact Finset.insert_subset_iff.mpr ⟨h,sample_subset hf⟩
    have hh:=Finset.card_le_card H
    rw [Finset.card_insert_of_notMem (hub_not_sample f 0),sample_card] at hh
    omega
  · have hg:∀ i:Fin b,∃ y:Fin n,Sum.inr (i,y)∈D ∧ f i≠y:=by
      intro i
      obtain ⟨v,hv,he⟩:=hD (Sum.inr (i,f i))
      cases v with
      | inl j => have hj:j=0:=Subsingleton.elim _ _; subst j; exact (h hv).elim
      | inr v =>
        rcases v with ⟨j,y⟩
        obtain ⟨rfl,hne,_⟩:=(M.adj_blocks i j (f i) y).1 he
        exact ⟨y,hv,hne⟩
    choose g hg using hg
    have H: (sampleSet f ∪ sampleSet g : Finset (V b n 1))⊆D:=Finset.union_subset (sample_subset hf) (sample_subset fun i=>(hg i).1)
    have hh:=Finset.card_le_card H
    rw [Finset.card_union_of_disjoint (disjoint_samples fun i=>(hg i).2),sample_card,sample_card] at hh
    omega

lemma first_dom_witness {n b:ℕ} (hn:2≤n) (hb:0<b) :
    TotDom ((firstModel hn).graph b) (selectedSet (s:=1) (fun _:Fin b=>oneV hn)) := by
  apply selected_dominates
  · intro i; simp
  · intro j; have hj:j=0:=Subsingleton.elim _ _; subst j; exact ⟨⟨0,hb⟩,first_port_one hn⟩

theorem first_gamma {n b:ℕ} (hn:3≤n) (hb:0<b) : gamma ((firstModel (by omega:2≤n)).graph b)=b+1 := by
  let hn2:2≤n:=by omega
  have h:=first_dom_witness hn2 hb
  apply le_antisymm
  · have H:=gamma_le h
    rw [selected_card] at H; omega
  · apply gamma_ge ⟨_,h⟩
    intro D hD; exact first_dom_lower hn hb hD

/-- A surjective choice of a port label for each block. -/
def pickPort {b s:ℕ} (hs:0<s) (i:Fin b) : Fin s := if hi:i.val<s then ⟨i.val,hi⟩ else ⟨0,hs⟩
lemma pickPort_surj {b s:ℕ} (hs:0<s) (hbs:s≤b) : Function.Surjective (pickPort (b:=b) hs) := by
  intro j
  refine ⟨⟨j.val,j.isLt.trans_le hbs⟩,?_⟩
  simp [pickPort,j.isLt]

theorem high_gamma_upper {b n s:ℕ} (hs:0<s) (hbs:s≤b) (hsn:s≤n) (he:Even s) :
    gamma ((highModel hsn he).graph b)≤b+s := by
  let f:Fin b→Fin n:=fun i=>portLabel hsn (pickPort hs i)
  have h:TotDom ((highModel hsn he).graph b) (selectedSet f):=by
    apply selected_dominates
    · intro i; simp [f]
    · intro j; obtain ⟨i,hi⟩:=pickPort_surj hs hbs j; exact ⟨i,by simp [f,hi]⟩
  have H:=gamma_le h
  rw [selected_card] at H; omega
end
end Graffiti247

import Maximal
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α : Type*} [DecidableEq α]

/-- Every t-set misses at least one of its l-subsets as a trace. -/
def Avoid (X : Finset α) (F : Fam α) (t l : ℕ) : Prop :=
  ∀ S⊆X,S.card=t → ∃ a⊆S,a.card=l ∧ ∀ f∈F,f∩S≠a
def compl (X : Finset α) (F : Fam α) : Fam α := X.powerset\F
def short (X : Finset α) (t : ℕ) : Fam α := X.powerset.filter fun a=>a.card<t
def large (X : Finset α) (t : ℕ) : Fam α := X.powerset.filter fun a=>t≤a.card

@[simp] lemma mem_compl {X : Finset α} {F : Fam α} {a : Finset α} :
    a∈compl X F ↔ a⊆X ∧ a∉F := by simp [compl]
lemma compl_on (X : Finset α) (F : Fam α) : On X (compl X F) := sdiff_subset
lemma card_compl_add {X : Finset α} {F : Fam α} (h : On X F) :
    (compl X F).card+F.card=X.powerset.card := card_sdiff_add_card_eq_card h

lemma missing_cube {X : Finset α} {F : Fam α} {t l : ℕ}
    (ht : t≤X.card) (h : Avoid X F t l) :
    ∀ d⊆X,d.card=X.card-t→∃ a,Cube (compl X F) a d ∧ a.card=l := by
  intro d hd hdc
  let S:=X\d
  have hSX : S⊆X:=sdiff_subset
  have hSc : S.card=t := by
    change (X\d).card=t
    rw [card_sdiff_of_subset hd,hdc]
    omega
  obtain ⟨a,ha,hal,H⟩:=h S hSX hSc
  have had : Disjoint a d := disjoint_left.mpr fun x hx hy=>(mem_sdiff.mp (ha hx)).2 hy
  refine ⟨a,⟨had,?_⟩,hal⟩
  intro s hs
  refine mem_compl.mpr ⟨union_subset (ha.trans hSX) (hs.trans hd),?_⟩
  intro hF
  apply H (a∪s) hF
  ext x
  constructor
  · intro hx
    obtain ⟨hxu,hxS⟩:=mem_inter.mp hx
    rcases mem_union.mp hxu with H|H
    · exact H
    · exact False.elim ((mem_sdiff.mp hxS).2 (hs H))
  · intro hx
    exact mem_inter.mpr ⟨mem_union_left _ hx,ha hx⟩

lemma avoid_of_cubes {X : Finset α} {F : Fam α} {t l : ℕ}
    (hF : On X F)
    (H : ∀ d⊆X,d.card=X.card-t→∃ a,Cube (compl X F) a d ∧ a.card=l) :
    Avoid X F t l := by
  intro S hSX hSc
  let d:=X\S
  have hdX : d⊆X := sdiff_subset
  have hdC : d.card=X.card-t := by
    change (X\S).card=X.card-t
    rw [card_sdiff_of_subset hSX,hSc]
  obtain ⟨a,ha,hal⟩:=H d hdX hdC
  have haX := (mem_compl.mp (cube_bottom ha)).1
  have haS : a⊆S := by
    intro x hx
    by_contra hn
    exact (disjoint_left.mp ha.1 hx) (mem_sdiff.mpr ⟨haX hx,hn⟩)
  refine ⟨a,haS,hal,?_⟩
  intro f hf he
  have hfX := mem_powerset.mp (hF hf)
  have heq : a∪(f∩d)=f := by
    rw [← he]
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hx|hx <;> exact (mem_inter.mp hx).1
    · intro hx
      by_cases hxS : x∈S
      · exact mem_union_left _ (mem_inter.mpr ⟨hx,hxS⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hfX hx,hxS⟩⟩)
  have hh := ha.2 (f∩d) inter_subset_right
  rw [heq] at hh
  exact (mem_compl.mp hh).2 hf

lemma card_large_small (X : Finset α) (t : ℕ) (ht : t≤X.card) :
    (large X t).card=(small X (X.card-t)).card := by
  have H : (large X t).image (fun a=>X\a)=small X (X.card-t) := by
    ext d
    constructor
    · intro hd
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hd
      obtain ⟨haX,hat⟩:=mem_filter.mp ha
      have haX': a⊆X:=mem_powerset.mp haX
      exact mem_small.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset haX']; omega⟩
    · intro hd
      obtain ⟨hdX,hdc⟩:=mem_small.mp hd
      refine mem_image.mpr ⟨X\d,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩,Finset.sdiff_sdiff_eq_self hdX⟩
      rw [card_sdiff_of_subset hdX]
      omega
  rw [← H,card_image_of_injOn]
  intro a ha b hb he
  have haX := mem_powerset.mp (mem_filter.mp ha).1
  have hbX := mem_powerset.mp (mem_filter.mp hb).1
  have H' := congrArg (fun c : Finset α=>X\c) he
  change X\(X\a)=X\(X\b) at H'
  rwa [Finset.sdiff_sdiff_eq_self haX,Finset.sdiff_sdiff_eq_self hbX] at H'

lemma card_small_add_short (X : Finset α) (t : ℕ) (ht : t≤X.card) :
    (small X (X.card-t)).card+(short X t).card=X.powerset.card := by
  rw [← card_large_small X t ht]
  unfold large short
  simp only [← Nat.not_le]
  exact card_filter_add_card_filter_not (fun a : Finset α=>t≤a.card)

lemma avoid_bound {X : Finset α} {F : Fam α} {t l : ℕ}
    (hF : On X F) (ht : t≤X.card) (h : Avoid X F t l) : F.card≤(short X t).card := by
  have H := small_le_strong (Nat.sub_le X.card t) (missing_cube ht h)
  have hc := (card_le_card H).trans (strong_lower (compl X F))
  have HU:=card_compl_add hF
  have HX:=card_small_add_short X t ht
  omega

lemma avoid_maxCube {X : Finset α} {F : Fam α} {t l : ℕ}
    (hF : On X F) (ht : t≤X.card) (hl : l≤t) (h : Avoid X F t l)
    (hc : F.card=(short X t).card) : MaxCube X (compl X F) (X.card-t) l := by
  refine ⟨compl_on X F,Nat.sub_le _ _,?_,?_,missing_cube ht h⟩
  · omega
  · have H := card_compl_add hF
    have H' := card_small_add_short X t ht
    omega

lemma avoid_zero {X : Finset α} {F : Fam α} (h : Avoid X F 0 0) : F=∅ := by
  obtain ⟨a,ha,-,H⟩:=h ∅ (empty_subset _) rfl
  have he : a=∅ := subset_empty.mp ha
  by_contra hne
  obtain ⟨f,hf⟩:=nonempty_iff_ne_empty.mpr hne
  exact H f hf (by simp [he])

#print axioms avoid_maxCube
#print axioms avoid_bound
end
end FQ

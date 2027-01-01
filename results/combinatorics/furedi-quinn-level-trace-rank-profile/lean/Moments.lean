import Euler
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α : Type*} [DecidableEq α]

def ones (U : Fam α) (S : Finset α) : Fam α := U.filter fun a=>S⊆a
@[simp] lemma mem_ones {U : Fam α} {S a : Finset α} : a∈ones U S ↔ a∈U ∧ S⊆a := by simp [ones]

lemma fixed_one_ext (U : Fam α) (x : α) (h : Ext U) :
    Ext (U.filter fun a=>x∈a) := by
  let V:=U.filter fun a=>x∈a
  have h0 : slice0 V x=∅ := by
    ext a
    simp [V]
  have h1 : slice1 V x=slice1 U x := by
    ext a
    simp [V]
  unfold Ext
  change (strong V).card=V.card
  rw [strong_card_slice V x,← card_memberSubfamily_add_card_nonMemberSubfamily x V]
  change (strong (slice0 V x)∪strong (slice1 V x)).card+
    (strong (slice0 V x∩slice1 V x)).card=(slice1 V x).card+(slice0 V x).card
  rw [h0,h1]
  simpa [strong_empty,Ext] using (ext_slices U x h).2.1

lemma ones_ext (U : Fam α) (h : Ext U) (S : Finset α) : Ext (ones U S) := by
  induction S using Finset.induction_on with
  | empty => simpa [ones]
  | insert x S hx ih =>
    have E : ones U (insert x S)=(ones U S).filter fun a=>x∈a := by
      ext a
      simp only [mem_ones,mem_filter,insert_subset_iff]
      tauto
    rw [E]
    exact fixed_one_ext _ x ih
lemma ones_on {X : Finset α} {U : Fam α} (h : On X U) (S : Finset α) : On X (ones U S) :=
  (filter_subset _ _).trans h

lemma origins_ones (U : Fam α) (d S : Finset α) :
    origins (ones U S) d=(origins U d).filter fun a=>S⊆a := by
  ext a
  simp only [mem_origins,mem_filter]
  constructor
  · intro H
    exact ⟨cube_mono (filter_subset _ _) H,(mem_ones.mp (cube_bottom H)).2⟩
  · rintro ⟨H,hS⟩
    exact ⟨H.1,fun v hv=>mem_ones.mpr ⟨H.2 v hv,hS.trans subset_union_left⟩⟩

lemma origin_ones_count (U : Fam α) (d S : Finset α) :
    ((origins (ones U S) d).card:ℤ)=∑ a∈origins U d,if S⊆a then (1:ℤ) else 0 := by
  rw [origins_ones,← sum_filter]
  simp

lemma count_subsets_in (X a : Finset α) (ha : a⊆X) (k : ℕ) :
    (∑ S∈X.powersetCard k,if S⊆a then (1:ℤ) else 0)=(a.card.choose k:ℤ) := by
  rw [← sum_filter]
  have E : (X.powersetCard k).filter (fun S=>S⊆a)=a.powersetCard k := by
    ext S
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨-,h⟩,hS⟩; exact ⟨hS,h⟩
    · rintro ⟨hS,h⟩; exact ⟨⟨hS.trans ha,h⟩,hS⟩
  rw [E]
  simp [card_powersetCard]

def raw (U : Fam α) (k : ℕ) : ℤ := ∑ a∈U, (a.card.choose k:ℤ)
def altRaw (X : Finset α) (U : Fam α) (k : ℕ) : ℤ :=
  ∑ d∈X.powerset,(-1:ℤ)^d.card*raw (origins U d) k

lemma altRaw_faces (X : Finset α) (U : Fam α) (hU : On X U) (k : ℕ) :
    (∑ S∈X.powersetCard k,chi X (ones U S))=altRaw X U k := by
  simp only [chi,altRaw,raw,origin_ones_count]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← mul_sum,Finset.sum_comm]
  congr 1
  apply sum_congr rfl
  intro a ha
  have hA := mem_powerset.mp (hU (cube_bottom (mem_origins.mp ha)))
  exact count_subsets_in X a hA k

lemma MaxCube.altRaw {X : Finset α} {U : Fam α} {r l k : ℕ}
    (h : MaxCube X U r l) (hk : k≤r) :
    FQ.altRaw X U k=(X.card.choose k:ℤ) := by
  rw [← altRaw_faces X U h.on k]
  have H (S : Finset α) (hS : S∈X.powersetCard k) : chi X (ones U S)=1 := by
    obtain ⟨hSX,hSc⟩:=mem_powersetCard.mp hS
    have Hs : S∈strong U := by
      rw [h.strong_eq]
      exact mem_small.mpr ⟨hSX,hSc ▸ hk⟩
    obtain ⟨a,ha⟩:=mem_strong.mp Hs
    have hN : (ones U S).Nonempty :=
      ⟨a∪S,mem_ones.mpr ⟨cube_top ha,subset_union_right⟩⟩
    rw [chi_ext X (ones U S) (ones_on h.on S) (ones_ext U h.ext S),if_pos hN]
  rw [sum_congr rfl H]
  simp [card_powersetCard]

#print axioms MaxCube.altRaw
end
end FQ

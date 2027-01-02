import Mathlib.Order.Birkhoff
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section
open Finset Set Function
open scoped BigOperators Classical
namespace DS
variable {α : Type*} [Fintype α] [PartialOrder α]

def Down (I : Finset α) : Prop := ∀ x∈I,∀ y : α,y≤x → y∈I
def ideals (α : Type*) [Fintype α] [PartialOrder α] : Finset (Finset α) :=
  Finset.univ.powerset.filter Down
def countI (α : Type*) [Fintype α] [PartialOrder α] : ℕ := (ideals α).card
def up (a : α) : ℕ := ((ideals α).filter (a∈·)).card
def delta (a : α) : ℤ := 2*(up a:ℤ)-(countI α:ℤ)
def mins (α : Type*) [Fintype α] [PartialOrder α] : Finset α :=
  Finset.univ.filter (fun a=>∀ b : α,b≤a → b=a)
def rest (α : Type*) [Fintype α] [PartialOrder α] : Finset α := Finset.univ\mins α
def t (α : Type*) [Fintype α] [PartialOrder α] : ℕ := (mins α).card
def r (α : Type*) [Fintype α] [PartialOrder α] : ℕ := (rest α).card
def score (q : ℝ) (α : Type*) [Fintype α] [PartialOrder α] : ℝ := ∑ a : α,q^(delta a)
def minScore (q : ℝ) (α : Type*) [Fintype α] [PartialOrder α] : ℝ := ∑ a∈mins α,q^(delta a)
def Anti (α : Type*) [PartialOrder α] : Prop := ∀ a b : α,a≤b → a=b
def ChainRest (α : Type*) [Fintype α] [PartialOrder α] : Prop :=
  ∀ a∈rest α,∀ b∈rest α,a≤b ∨ b≤a
def Star (α : Type*) [Fintype α] [PartialOrder α] : Prop :=
  t α=3 ∧ r α=1 ∧ ∀ a∈mins α,∀ b∈rest α,a<b

@[simp] theorem mem_ideals {I : Finset α} : I∈ideals α ↔ Down I := by
  simp [ideals]
@[simp] theorem mem_mins {a : α} : a∈mins α ↔ ∀ b : α,b≤a → b=a := by
  simp [mins]
@[simp] theorem mem_rest {a : α} : a∈rest α ↔ a∉mins α := by simp [rest]
theorem parts_card : t α+r α=Fintype.card α := by
  unfold t r rest
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [Nat.add_sub_of_le (Finset.card_le_univ _)]
theorem mins_rest_disjoint : Disjoint (mins α) (rest α) := by simp [rest,Finset.disjoint_sdiff]
theorem mins_rest_union : mins α∪rest α=Finset.univ := by simp [rest]
theorem min_le (a : α) : ∃ b∈mins α,b≤a := by
  obtain ⟨b,hb,hmin⟩ := (Set.Iic a : Set α).toFinite.exists_minimal ⟨a,le_rfl⟩
  refine ⟨b,mem_mins.mpr ?_,hb⟩
  intro c hc
  exact le_antisymm hc (hmin (hc.trans hb) hc)
theorem t_pos (hn : 0<Fintype.card α) : 0<t α := by
  haveI : Nonempty α := Fintype.card_pos_iff.mp hn
  obtain ⟨b,hb,_⟩ := min_le (Classical.choice ‹Nonempty α›)
  exact Finset.card_pos.mpr ⟨b,hb⟩
theorem rest_pos_iff : 0<r α ↔ ¬Anti α := by
  rw [r,Finset.card_pos]
  constructor
  · rintro ⟨a,ha⟩ h
    exact (mem_rest.mp ha) (mem_mins.mpr fun b hb=>h b a hb)
  · intro hn
    by_contra! h
    apply hn
    intro a b hab
    have hb : b∈mins α := by
      by_contra h'
      exact Finset.notMem_empty b (h ▸ mem_rest.mpr h')
    exact mem_mins.mp hb a hab
theorem min_below_rest {x : α} (hx : x∈rest α) : ∃ a∈mins α,a<x := by
  obtain ⟨a,ha,hle⟩ := min_le x
  refine ⟨a,ha,lt_of_le_of_ne hle ?_⟩
  intro e; exact (mem_rest.mp hx) (e ▸ ha)
theorem ideals_nonempty : (∅ : Finset α)∈ideals α := by simp [Down]
def principal (a : α) : Finset α := Finset.univ.filter (·≤a)
@[simp] theorem mem_principal {a b : α} : b∈principal a ↔ b≤a := by simp [principal]
theorem principal_ideal (a : α) : principal a∈ideals α := by
  rw [mem_ideals]
  intro x hx y hy; exact mem_principal.mpr (hy.trans (mem_principal.mp hx))
theorem principal_inj : Injective (principal : α→Finset α) := by
  intro a b h
  apply le_antisymm
  · have h' : a∈principal a := mem_principal.mpr le_rfl
    rwa [h,mem_principal] at h'
  · have h' : b∈principal b := mem_principal.mpr le_rfl
    rwa [←h,mem_principal] at h'
theorem principal_nonempty (a : α) : (principal a).Nonempty := ⟨a,mem_principal.mpr le_rfl⟩
theorem count_ge : Fintype.card α+1≤countI α := by
  let S := (Finset.univ : Finset α).image principal
  have he : (∅:Finset α)∉S := by
    simp only [S,Finset.mem_image,Finset.mem_univ,true_and]
    rintro ⟨x,hx⟩
    exact (principal_nonempty x).ne_empty hx
  have hcard : S.card=Fintype.card α := by
    rw [Finset.card_image_of_injective _ principal_inj,Finset.card_univ]
  have hsub : insert ∅ S⊆ideals α := by
    intro I hI; rcases Finset.mem_insert.mp hI with rfl|hI
    · exact ideals_nonempty
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hI
      exact principal_ideal a
  have hle : Fintype.card α+1≤(insert ∅ S).card := by rw [←hcard,Finset.card_insert_of_notMem he]
  exact hle.trans (Finset.card_le_card hsub)
theorem count_le : countI α≤2^Fintype.card α := by
  unfold countI ideals
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_powerset,Finset.card_univ])

theorem score_split (q : ℝ) :
    score q α=minScore q α+∑ a∈rest α,q^(delta a) := by
  unfold score minScore
  rw [←Finset.sum_union mins_rest_disjoint,mins_rest_union]
theorem score_gt_min {q : ℝ} (hq : 0<q) (hr : 0<r α) :
    minScore q α<score q α := by
  rw [score_split]
  have hp : 0<∑ a∈rest α,q^(delta a) := by
    apply Finset.sum_pos
    · intro a ha; exact zpow_pos hq _
    · exact Finset.card_pos.mp hr
  linarith
end DS

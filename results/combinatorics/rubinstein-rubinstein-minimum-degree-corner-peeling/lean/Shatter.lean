import Example
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace CornerPeeling
open Finset
open scoped BigOperators
variable {α:Type} [Fintype α] [DecidableEq α]

def traces (D:Class α) (S:Concept α) : Class α := D.image (fun v=>v∩S)
def Shattered (D:Class α) (S:Concept α) : Prop := S.powerset ⊆ traces D S
instance (D:Class α) (S:Concept α) : Decidable (Shattered D S) :=
  inferInstanceAs (Decidable (S.powerset⊆traces D S))
def shatSets (D:Class α) : Class α := (univ:Concept α).powerset.filter (Shattered D)
def Ample (D:Class α) : Prop := (shatSets D).card=D.card
def HasVCDim (D:Class α) (d:ℕ) : Prop :=
  (∃ S:Concept α, Shattered D S ∧ S.card=d) ∧ ∀ S:Concept α, Shattered D S→S.card≤d

lemma shat_iff {D:Class α} {S:Concept α} :
    Shattered D S ↔ ∀ R⊆S, ∃ v∈D, v∩S=R := by
  constructor
  · intro h R hr
    exact mem_image.mp (h (mem_powerset.mpr hr))
  · intro h R hr
    exact mem_image.mpr (h R (mem_powerset.mp hr))
lemma shat_hereditary {D:Class α} {S T:Concept α} (hs:Shattered D S) (ht:T⊆S) :
    Shattered D T := by
  apply shat_iff.mpr
  intro R hr
  obtain ⟨v,hv,he⟩:=shat_iff.mp hs R (Subset.trans hr ht)
  refine ⟨v,hv,?_⟩
  ext i
  constructor
  · intro hi
    have H : i∈v∩S := mem_inter.mpr ⟨(mem_inter.mp hi).1,ht (mem_inter.mp hi).2⟩
    rwa [he] at H
  · intro hi
    have H : i∈v∩S := by rwa [he]
    exact mem_inter.mpr ⟨(mem_inter.mp H).1,hr hi⟩

lemma mem_shatSets (D:Class α) (S:Concept α) : S∈shatSets D ↔ Shattered D S := by
  simp [shatSets]

-- The exact family of shattered sets in our two-cube example.
def Allowed : Family := P.powerset ∪ Q.powerset ∪ {{a},{b}}
lemma card_P : P.card=3 := by decide +kernel
lemma card_Q : Q.card=3 := by decide +kernel
lemma disj_PQ : Disjoint P Q := by decide +kernel
lemma a_not_P : a∉P := by decide +kernel
lemma a_not_Q : a∉Q := by decide +kernel
lemma b_not_P : b∉P := by decide +kernel
lemma b_not_Q : b∉Q := by decide +kernel

lemma P_shattered : Shattered C P := by
  apply shat_iff.mpr
  intro R hr
  refine ⟨insert a R, mem_C.mpr (Or.inr (Or.inl (mem_A.mpr ⟨R,hr,rfl⟩))),?_⟩
  ext i
  simp only [mem_inter,mem_insert]
  constructor
  · rintro ⟨rfl|hi,hp⟩
    · exact (a_not_P hp).elim
    · exact hi
  · intro hi; exact ⟨Or.inr hi,hr hi⟩

lemma Q_shattered : Shattered C Q := by
  apply shat_iff.mpr
  intro R hr
  refine ⟨insert b R, mem_C.mpr (Or.inr (Or.inr (mem_B.mpr ⟨R,hr,rfl⟩))),?_⟩
  ext i
  simp only [mem_inter,mem_insert]
  constructor
  · rintro ⟨rfl|hi,hq⟩
    · exact (b_not_Q hq).elim
    · exact hi
  · intro hi; exact ⟨Or.inr hi,hr hi⟩
lemma a_shattered : Shattered C ({a}:Vertex) := by decide +kernel
lemma b_shattered : Shattered C ({b}:Vertex) := by decide +kernel

lemma allowed_shattered {S:Vertex} (h:S∈Allowed) : Shattered C S := by
  simp only [Allowed,mem_union,mem_powerset,mem_insert,mem_singleton] at h
  rcases h with (hp|hq)|ha|hb
  · exact shat_hereditary P_shattered hp
  · exact shat_hereditary Q_shattered hq
  · rw [ha]; exact a_shattered
  · rw [hb]; exact b_shattered

lemma parts (i:Coord) : i∈P ∨ i∈Q ∨ i=a ∨ i=b := by
  have H : ∀ i:Coord,i∈P ∨ i∈Q ∨ i=a ∨ i=b := by decide +kernel
  exact H i
lemma pair_spec : ∀ i j:Coord, i≠j → (({i,j}:Vertex)∈Allowed ↔
    (i∈P ∧ j∈P) ∨ (i∈Q ∧ j∈Q)) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma bad_pair : ∀ i j:Coord, ({i,j}:Vertex)∉Allowed →
    ¬Shattered C ({i,j}:Vertex) := by decide +kernel

lemma pair_of_shat {S:Vertex} (hS:Shattered C S) {i j:Coord} (hi:i∈S) (hj:j∈S) (hne:i≠j) :
    (i∈P ∧ j∈P) ∨ (i∈Q ∧ j∈Q) := by
  apply (pair_spec _ _ hne).mp
  by_contra hb
  have he : ({i,j}:Vertex)⊆S := by simp [insert_subset_iff,hi,hj]
  exact bad_pair i j hb (shat_hereditary hS he)

lemma shat_allowed {S:Vertex} (hS:Shattered C S) : S∈Allowed := by
  by_cases hn:S.Nonempty
  · have hspos : 0<S.card := card_pos.mpr hn
    obtain ⟨i,hi⟩:=hn
    rcases parts i with hp|hq|ha|hb
    · have hsub : S⊆P := by
        intro j hj
        by_cases he:j=i
        · simpa [he] using hp
        rcases pair_of_shat hS hi hj (Ne.symm he) with h|h
        · exact h.2
        · exact (Finset.disjoint_left.mp disj_PQ hp h.1).elim
      exact mem_union_left _ (mem_union_left _ (mem_powerset.mpr hsub))
    · have hsub : S⊆Q := by
        intro j hj
        by_cases he:j=i
        · simpa [he] using hq
        rcases pair_of_shat hS hi hj (Ne.symm he) with h|h
        · exact (Finset.disjoint_left.mp disj_PQ h.1 hq).elim
        · exact h.2
      exact mem_union_left _ (mem_union_right _ (mem_powerset.mpr hsub))
    · subst i
      have hsub : S⊆({a}:Vertex) := by
        intro j hj; by_cases he:j=a
        · simp [he]
        rcases pair_of_shat hS hi hj (Ne.symm he) with h|h
        · exact (a_not_P h.1).elim
        · exact (a_not_Q h.1).elim
      have he:S={a} := eq_of_subset_of_card_le hsub (by simpa using hspos)
      rw [he]; simp [Allowed]
    · subst i
      have hsub : S⊆({b}:Vertex) := by
        intro j hj; by_cases he:j=b
        · simp [he]
        rcases pair_of_shat hS hi hj (Ne.symm he) with h|h
        · exact (b_not_P h.1).elim
        · exact (b_not_Q h.1).elim
      have he:S={b} := eq_of_subset_of_card_le hsub (by simpa using hspos)
      rw [he]; simp [Allowed]
  · have he:S=∅ := not_nonempty_iff_eq_empty.mp hn
    rw [he]; simp [Allowed]

theorem shattered_exact : shatSets C=Allowed := by
  ext S
  rw [mem_shatSets]
  exact ⟨shat_allowed,allowed_shattered⟩

lemma card_Allowed : Allowed.card=17 := by decide +kernel
theorem ample : Ample C := by rw [Ample,shattered_exact,card_Allowed,card_C]
theorem vc_three : HasVCDim C 3 := by
  refine ⟨⟨P,P_shattered,card_P⟩,?_⟩
  intro S hs
  have h:=shat_allowed hs
  simp only [Allowed,mem_union,mem_powerset,mem_insert,mem_singleton] at h
  rcases h with (h|h)|rfl|rfl
  · exact (card_le_card h).trans_eq card_P
  · exact (card_le_card h).trans_eq card_Q
  · simp
  · simp

lemma sauer93 : (∑ j∈Finset.range 4, Nat.choose 8 j)=93 := by decide +kernel
theorem not_maximum : C.card ≠ ∑ j∈Finset.range 4, Nat.choose 8 j := by
  rw [card_C,sauer93]; decide
end CornerPeeling

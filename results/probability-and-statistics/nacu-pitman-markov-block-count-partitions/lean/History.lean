import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Finset
namespace EPPF
variable {n k : ℕ}
def canonical (f : Fin n → Fin k) : Prop := Function.Surjective f ∧
  ∀ i j : Fin k, i < j → ∀ t, f t = j → ∃ s, s < t ∧ f s = i
def freq (f : Fin n → Fin k) (j : Fin k) := (univ.filter fun i => f i = j).card
def sizes (f : Fin n → Fin k) : List ℕ := List.ofFn fun j => freq f j - 1
def history (f : Fin n → Fin k) (t : Fin n) : Prop := ∀ s < t, f s ≠ f t
def fresh (f : Fin n → Fin k) : Fin (n+1) → Fin (k+1) :=
  Fin.snoc (Fin.castSucc ∘ f) (Fin.last k)
@[simp] lemma fresh_old (f : Fin n → Fin k) (i : Fin n) :
    fresh f i.castSucc = (f i).castSucc := by simp [fresh]
@[simp] lemma fresh_last (f : Fin n → Fin k) :
    fresh f (Fin.last n) = Fin.last k := by simp [fresh]
@[simp] lemma sizes_length (f : Fin n → Fin k) : (sizes f).length = k := by simp [sizes]
lemma sizes_sum {f : Fin n → Fin k} (hf : canonical f) : (sizes f).sum + k = n := by
  rw [sizes,List.sum_ofFn]
  have h : ∑ j, (freq f j - 1 + 1) = ∑ j, freq f j := by
    refine sum_congr rfl ?_
    intro j _
    obtain ⟨i,hi⟩ := hf.1 j
    exact Nat.sub_add_cancel (show 0 < freq f j from card_pos.mpr ⟨i,by simp [hi]⟩)
  rw [sum_add_distrib] at h
  unfold freq at *
  rw [sum_card_fiberwise_eq_card_filter] at h
  simpa using h
lemma earlier {t : Fin (n+1)} (ht : t < Fin.last n) : ∃ i : Fin n, i.castSucc = t :=
  ⟨⟨t.val,ht⟩,Fin.ext rfl⟩
@[simp] lemma history_last (f : Fin n → Fin k) : history (fresh f) (Fin.last n) := by
  intro s hs
  obtain ⟨i,rfl⟩ := earlier hs
  rw [fresh_old,fresh_last]
  exact (Fin.castSucc_lt_last _).ne
@[simp] lemma history_old (f : Fin n → Fin k) (i : Fin n) :
    history (fresh f) i.castSucc ↔ history f i := by
  constructor
  · intro h s hs e
    exact h s.castSucc (by simpa using hs) (by simp [e])
  · intro h t ht
    obtain ⟨s,rfl⟩ := earlier (ht.trans (Fin.castSucc_lt_last i))
    simpa using h s (by simpa using ht)
@[simp] lemma canonical_fresh (f : Fin n → Fin k) : canonical (fresh f) ↔ canonical f := by
  constructor
  · rintro ⟨sur,ord⟩
    constructor
    · intro i
      obtain ⟨t,ht⟩ := sur i.castSucc
      revert ht; induction t using Fin.lastCases
      · intro h
        rw [fresh_last] at h
        exact False.elim ((Fin.castSucc_lt_last i).ne h.symm)
      · rename_i j; intro hj; exact ⟨j,by simpa using hj⟩
    · intro i j hij t ht
      obtain ⟨s,hs,e⟩ := ord i.castSucc j.castSucc (by simpa using hij) t.castSucc (by simp [ht])
      obtain ⟨u,rfl⟩ := earlier (hs.trans (Fin.castSucc_lt_last t))
      exact ⟨u,by simpa using hs,by simpa using e⟩
  · rintro ⟨sur,ord⟩
    constructor
    · intro j
      induction j using Fin.lastCases with
      | last => exact ⟨_,fresh_last f⟩
      | cast i =>
        obtain ⟨t,ht⟩ := sur i
        exact ⟨t.castSucc,by simp [ht]⟩
    · intro i j hij t ht
      subst j
      obtain ⟨a,rfl⟩ := earlier (hij.trans_le (Fin.le_last _))
      induction t using Fin.lastCases with
      | last =>
        obtain ⟨s,hs⟩ := sur a
        exact ⟨s.castSucc,Fin.castSucc_lt_last _,by simp [hs]⟩
      | cast u =>
        obtain ⟨s,hs,he⟩ := ord a (f u) (by simpa using hij) u rfl
        exact ⟨s.castSucc,by simpa using hs,by simp [he]⟩
lemma freq_sum (f : Fin n → Fin k) (j : Fin k) :
    freq f j = ∑ i, if f i = j then 1 else 0 := by
  rw [← sum_filter];simp [freq]
@[simp] lemma sizes_fresh (f : Fin n → Fin k) : sizes (fresh f) = sizes f ++ [0] := by
  have old (j : Fin k) : freq (fresh f) j.castSucc = freq f j := by
    rw [freq_sum,Fin.sum_univ_castSucc,freq_sum]
    simp [(Fin.castSucc_lt_last j).ne.symm]
  have last : freq (fresh f) (Fin.last k) = 1 := by
    rw [freq_sum,Fin.sum_univ_castSucc]
    simp [fun j : Fin k => (Fin.castSucc_lt_last j).ne]
  rw [sizes,List.ofFn_succ',List.concat_eq_append]
  simp only [old,last,Nat.sub_self,sizes]
lemma fresh_unique {g : Fin (n+1) → Fin (k+1)}
    (hg : canonical g) (hl : history g (Fin.last n)) :
    ∃! f : Fin n → Fin k, canonical f ∧ fresh f = g := by
  have last : g (Fin.last n) = Fin.last k := by
    by_contra h
    obtain ⟨t,ht⟩ := hg.1 (Fin.last k)
    obtain ⟨s,hs,he⟩ := hg.2 _ _ (lt_of_le_of_ne (Fin.le_last _) h) t ht
    exact hl s (hs.trans_le (Fin.le_last _)) he
  have old (i : Fin n) : ∃ j : Fin k, j.castSucc = g i.castSucc :=
    earlier (lt_of_le_of_ne (Fin.le_last _) (by rw [← last];exact hl _ (Fin.castSucc_lt_last i)))
  choose f hf using old
  have eq : fresh f = g := by
    funext i
    induction i using Fin.lastCases with
    | last => exact (fresh_last f).trans last.symm
    | cast j => exact (fresh_old f j).trans (hf j)
  refine ⟨f,⟨(canonical_fresh f).mp (eq.symm ▸ hg),eq⟩,?_⟩
  intro y hy
  funext i
  have e := congrFun (hy.2.trans eq.symm) i.castSucc
  simpa using e
end EPPF

import Count
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.Perm

namespace SignedExtrema
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A label i : Fin n represents absolute label n-i. This matches newest-first histories.
    A word is an arbitrary permutation of these labels together with a sign at each position. -/
abbrev Word (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)
abbrev Decorated (m n : ℕ) := Word n × (Fin n → Fin (m+1))

/-- Zero-based rank in 1<...<n<-n<...<-1. -/
def letterRank {n : ℕ} (i : Fin n) (s : Bool) : ℕ :=
  if s then n + i.val else n - 1 - i.val

theorem rank_eq_label {n : ℕ} (i j : Fin n) (s t : Bool)
    (h : letterRank i s = letterRank j t) : i = j := by
  have hi := i.isLt
  have hj := j.isLt
  cases s <;> cases t <;> simp [letterRank] at h <;> apply Fin.ext <;> omega

theorem rank_old_new {n : ℕ} {i j : Fin n} (h : i < j) (s t : Bool) :
    letterRank j s < letterRank i t ↔ s = false := by
  have hi := i.isLt
  have hj := j.isLt
  have hij : i.val < j.val := h
  cases s <;> cases t <;> simp [letterRank] <;> omega

def key {m n : ℕ} (f : History m n) (i : Fin n) : ℕ ×ₗ ℕ :=
  toLex (m - (f i).2.val, letterRank i (f i).1)

theorem key_inj {m n : ℕ} (f : History m n) : Function.Injective (key f) := by
  intro i j h
  have he := congrArg (fun x : ℕ ×ₗ ℕ => (ofLex x).2) h
  exact rank_eq_label i j (f i).1 (f j).1 he

def keyEmbedding {m n : ℕ} (f : History m n) : Fin n ↪ ℕ ×ₗ ℕ := ⟨key f,key_inj f⟩

def keySet {m n : ℕ} (f : History m n) : Finset (ℕ ×ₗ ℕ) :=
  Finset.univ.map (keyEmbedding f)

theorem mem_keySet {m n : ℕ} (f : History m n) (i : Fin n) : key f i ∈ keySet f := by
  exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem card_keySet {m n : ℕ} (f : History m n) : (keySet f).card = n := by
  simp [keySet]

def keyIso {m n : ℕ} (f : History m n) : Fin n ≃ ↥(keySet f) :=
  Equiv.ofBijective (fun i => ⟨key f i,mem_keySet f i⟩) (by
    constructor
    · intro i j h
      exact key_inj f (congrArg Subtype.val h)
    · intro ⟨x,hx⟩
      obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hx
      exact ⟨i,Subtype.ext he⟩)

def sortPerm {m n : ℕ} (f : History m n) : Equiv.Perm (Fin n) :=
  ((keySet f).orderIsoOfFin (card_keySet f)).toEquiv.trans (keyIso f).symm

theorem sortPerm_key {m n : ℕ} (f : History m n) (i : Fin n) :
    key f (sortPerm f i) = (keySet f).orderEmbOfFin (card_keySet f) i := by
  have h := congrArg Subtype.val ((keyIso f).apply_symm_apply
    ((keySet f).orderIsoOfFin (card_keySet f) i))
  exact h

theorem sortPerm_sorted {m n : ℕ} (f : History m n) :
    StrictMono (key f ∘ sortPerm f) := by
  intro i j hij
  change key f (sortPerm f i) < key f (sortPerm f j)
  rw [sortPerm_key,sortPerm_key]
  exact ((keySet f).orderEmbOfFin (card_keySet f)).strictMono hij

theorem sorted_unique {m n : ℕ} (f : History m n) (π : Equiv.Perm (Fin n))
    (h : StrictMono (key f ∘ π)) : sortPerm f = π := by
  have he := Finset.orderEmbOfFin_unique (card_keySet f) (fun i => mem_keySet f (π i)) h
  apply Equiv.ext
  intro i
  apply key_inj f
  rw [sortPerm_key]
  exact (congrFun he i).symm

theorem key_before {m n : ℕ} (f : History m n) {i j : Fin n} (hij : i < j) :
    key f j < key f i ↔ before (f j) (f i) := by
  unfold key before
  rw [Prod.Lex.toLex_lt_toLex]
  simp only [rank_old_new hij]
  have hi := (f i).2.isLt
  have hj := (f j).2.isLt
  constructor <;> intro h
  · rcases h with h|⟨h,hb⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega,hb⟩
  · rcases h with h|⟨h,hb⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega,hb⟩

def unfoldWord {m n : ℕ} (d : Decorated m n) : History m n :=
  fun i => (d.1.2 (d.1.1.symm i),d.2 (d.1.1.symm i))

def wordKey {m n : ℕ} (d : Decorated m n) (i : Fin n) : ℕ ×ₗ ℕ :=
  toLex (m - (d.2 i).val,letterRank (d.1.1 i) (d.1.2 i))

def sorted {m n : ℕ} (d : Decorated m n) : Prop :=
  StrictMono (wordKey d)

def foldWord {m n : ℕ} (h : History m n) : Decorated m n :=
  ((sortPerm h,fun i => (h (sortPerm h i)).1),fun i => (h (sortPerm h i)).2)

theorem key_unfold {m n : ℕ} (d : Decorated m n) (i : Fin n) :
    key (unfoldWord d) (d.1.1 i) = wordKey d i := by
  simp [key,unfoldWord,wordKey]

theorem fold_sorted {m n : ℕ} (h : History m n) : sorted (foldWord h) :=
  sortPerm_sorted h

@[simp] theorem unfold_fold {m n : ℕ} (h : History m n) :
    unfoldWord (foldWord h) = h := by
  funext i
  simp [unfoldWord,foldWord]

theorem fold_unfold {m n : ℕ} (d : Decorated m n) (hs : sorted d) :
    foldWord (unfoldWord d) = d := by
  have he : sortPerm (unfoldWord d) = d.1.1 := by
    apply sorted_unique
    intro i j hij
    change key (unfoldWord d) (d.1.1 i) < key (unfoldWord d) (d.1.1 j)
    rw [key_unfold,key_unfold]
    exact hs hij
  rcases d with ⟨⟨π,s⟩,g⟩
  simp [foldWord,he,unfoldWord]

def sortEquiv (m n : ℕ) : History m n ≃ {d : Decorated m n // sorted d} where
  toFun h := ⟨foldWord h,fold_sorted h⟩
  invFun d := unfoldWord d.val
  left_inv := unfold_fold
  right_inv d := Subtype.ext (fold_unfold d.val d.property)

def wordAvoids {n : ℕ} (S : Finset Pattern) (w : Word n) : Prop :=
  ∀ i j : Fin n, i < j →
    let s := w.2 (w.1.symm j)
    let t := w.2 (w.1.symm i)
    if w.1.symm j < w.1.symm i then (true,s,t) ∉ S else (false,s,t) ∉ S

def allPositive {m n : ℕ} (d : Decorated m n) : Prop :=
  ∀ i, d.1.2 i = true → 0 < (d.2 i).val

theorem before_positions {m n : ℕ} (d : Decorated m n) (hs : sorted d)
    {i j : Fin n} (hij : i < j) :
    before (unfoldWord d j) (unfoldWord d i) ↔ d.1.1.symm j < d.1.1.symm i := by
  rw [← key_before (unfoldWord d) hij]
  have H (a : Fin n) : key (unfoldWord d) a = wordKey d (d.1.1.symm a) := by
    simpa using key_unfold d (d.1.1.symm a)
  rw [H,H]
  exact hs.lt_iff_lt

theorem good_word_iff {m n : ℕ} (S : Finset Pattern) (d : Decorated m n) (hs : sorted d) :
    good S (List.ofFn (unfoldWord d)) ↔ wordAvoids S d.1 ∧ allPositive d := by
  rw [good_iff]
  have hp : (∀ i, allowedHeight (unfoldWord d i)) ↔ allPositive d := by
    constructor
    · intro h i
      simpa [unfoldWord,allowedHeight] using h (d.1.1 i)
    · intro h i
      simpa [unfoldWord,allowedHeight] using h (d.1.1.symm i)
  rw [hp,and_comm]
  apply and_congr_left
  intro _
  unfold wordAvoids
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hij
  rw [pairGood,before_positions d hs hij]
  simp only [unfoldWord]
  by_cases hh : d.1.1.symm j < d.1.1.symm i <;> simp [hh]

theorem weight_unfold {m n : ℕ} (d : Decorated m n) :
    historyWeight (unfoldWord d) = ∑ i, (d.2 i).val := by
  unfold historyWeight
  exact Equiv.sum_comp d.1.1.symm (fun i => (d.2 i).val)

#print axioms sortEquiv
#print axioms good_word_iff
#print axioms weight_unfold
end
end SignedExtrema

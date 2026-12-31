import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

open Finset
namespace ALS

noncomputable def interval (m a b : ℕ) : Finset (Fin m) :=
  univ.filter (fun i => a ≤ i.val ∧ i.val<b)

theorem mem_interval {m a b : ℕ} {i : Fin m} :
    i∈interval m a b ↔ a ≤ i.val ∧ i.val<b := by simp [interval]

theorem interval_card {m a b : ℕ} (hab : a≤b) (hbm : b≤m) :
    (interval m a b).card=b-a := by
  classical
  have he : (interval m a b).image Fin.val=Finset.Ico a b := by
    ext x; constructor
    · rintro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_Ico.mpr (mem_interval.mp hi)
    · intro hx
      have hh := mem_Ico.mp hx
      exact mem_image.mpr ⟨⟨x,hh.2.trans_le hbm⟩,mem_interval.mpr hh,rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective,he]
  simp

noncomputable def roots (m l : ℕ) : Finset (Fin m) := interval m 0 l

theorem mem_roots {m l : ℕ} {i : Fin m} : i∈roots m l ↔ i.val<l := by
  simp [roots,mem_interval]

theorem roots_card {m l : ℕ} (hl : l≤m) : (roots m l).card=l := by
  simp [roots,interval_card (Nat.zero_le l) hl]

noncomputable def oppIn {m : ℕ} (w : Fin m→Bool) (c : Bool) (a b : ℕ) : Finset (Fin m) :=
  (interval m a b).filter (fun i=>w i≠c)

theorem mem_oppIn {m a b : ℕ} {w : Fin m→Bool} {c : Bool} {i : Fin m} :
    i∈oppIn w c a b ↔ a ≤ i.val ∧ i.val<b ∧ w i≠c := by
  simp [oppIn,mem_interval,and_assoc]

def idx (m n : ℕ) [NeZero m] : Fin m := ⟨n % m,Nat.mod_lt _ (NeZero.pos m)⟩

theorem idx_val {m n : ℕ} [NeZero m] (h : n<m) : (idx m n).val=n :=
  Nat.mod_eq_of_lt h

/-- Initial run consists of l copies of c followed by the opposite colour. -/
def RunPrefix {m : ℕ} [NeZero m] (w : Fin m→Bool) (l : ℕ) (c : Bool) : Prop :=
  0<l ∧ l<m ∧ (∀ i∈roots m l, w i=c) ∧ w (idx m l)≠c

/-- After the initial run, k opposite colours followed by the first
return to c. -/
def ReturnPrefix {m : ℕ} [NeZero m] (w : Fin m→Bool) (l k : ℕ) (c : Bool) : Prop :=
  RunPrefix w l c ∧ 0<k ∧ l+k<m ∧
  (∀ i∈interval m l (l+k), w i≠c) ∧ w (idx m (l+k))=c

theorem run_unique {m : ℕ} [NeZero m] {w : Fin m→Bool} {l l' : ℕ} {c c' : Bool}
    (h : RunPrefix w l c) (h' : RunPrefix w l' c') : l=l' ∧ c=c' := by
  have hc : c=c' := by
    have ha := h.2.2.1 (idx m 0) (mem_roots.mpr (by rw [idx_val (NeZero.pos m)]; exact h.1))
    have hb := h'.2.2.1 (idx m 0) (mem_roots.mpr (by rw [idx_val (NeZero.pos m)]; exact h'.1))
    exact ha.symm.trans hb
  subst c'
  refine ⟨le_antisymm ?_ ?_,rfl⟩
  · by_contra hn
    have hlt : l'<l := lt_of_not_ge hn
    exact h'.2.2.2 (h.2.2.1 _ (mem_roots.mpr (by rw [idx_val h'.2.1]; exact hlt)))
  · by_contra hn
    have hlt : l<l' := lt_of_not_ge hn
    exact h.2.2.2 (h'.2.2.1 _ (mem_roots.mpr (by rw [idx_val h.2.1]; exact hlt)))

theorem return_unique {m : ℕ} [NeZero m] {w : Fin m→Bool} {l l' k k' : ℕ} {c c' : Bool}
    (h : ReturnPrefix w l k c) (h' : ReturnPrefix w l' k' c') : l=l' ∧ k=k' ∧ c=c' := by
  obtain ⟨rfl,rfl⟩ := run_unique h.1 h'.1
  refine ⟨rfl,le_antisymm ?_ ?_,rfl⟩
  · by_contra hn
    have hlt : k'<k := lt_of_not_ge hn
    have hx : idx m (l+k')∈interval m l (l+k) := mem_interval.mpr (by rw [idx_val h'.2.2.1]; omega)
    exact h.2.2.2.1 _ hx h'.2.2.2.2
  · by_contra hn
    have hlt : k<k' := lt_of_not_ge hn
    have hx : idx m (l+k)∈interval m l (l+k') := mem_interval.mpr (by rw [idx_val h.2.2.1]; omega)
    exact h'.2.2.2.1 _ hx h.2.2.2.2

theorem opp_split_first {m : ℕ} [NeZero m] {w : Fin m→Bool} {l y : ℕ} {c : Bool}
    (h : RunPrefix w l c) (hy : l<y) :
    oppIn w c 0 y = insert (idx m l) (oppIn w c (l+1) y) := by
  ext i
  simp only [mem_oppIn,mem_insert,zero_le,true_and]
  constructor
  · rintro ⟨hi,hw⟩
    by_cases hEq : i.val=l
    · exact Or.inl (Fin.ext (hEq.trans (idx_val h.2.1).symm))
    · have hnot : ¬ i.val<l := fun hlt=>hw (h.2.2.1 _ (mem_roots.mpr hlt))
      exact Or.inr ⟨by omega,hi,hw⟩
  · rintro (rfl|⟨hi,hiy,hw⟩)
    · exact ⟨by rw [idx_val h.2.1]; exact hy,h.2.2.2⟩
    · exact ⟨hiy,hw⟩

theorem opp_split_return {m : ℕ} [NeZero m] {w : Fin m→Bool} {l k y : ℕ} {c : Bool}
    (h : ReturnPrefix w l k c) (hy : l+k<y) :
    oppIn w c 0 y = interval m l (l+k) ∪ oppIn w c (l+k+1) y := by
  ext i
  simp only [mem_oppIn,mem_interval,mem_union,zero_le,true_and]
  constructor
  · rintro ⟨hiy,hw⟩
    have hnot : ¬i.val<l := fun hlt=>hw (h.1.2.2.1 _ (mem_roots.mpr hlt))
    by_cases hj : i.val=l+k
    · have hh : i=idx m (l+k) := Fin.ext (hj.trans (idx_val h.2.2.1).symm)
      rw [hh] at hw; exact (hw h.2.2.2.2).elim
    by_cases hi : i.val<l+k
    · exact Or.inl ⟨by omega,hi⟩
    · exact Or.inr ⟨by omega,hiy,hw⟩
  · rintro (⟨hi,hij⟩|⟨hi,hiy,hw⟩)
    · exact ⟨hij.trans hy,h.2.2.2.1 _ (mem_interval.mpr ⟨hi,hij⟩)⟩
    · exact ⟨hiy,hw⟩

end ALS

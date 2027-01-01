import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Dedup
namespace WQ
open Finset
noncomputable section
abbrev Row := ℕ × ℕ
abbrev Board := List Row
def used (p : Board) : Finset ℕ := (p.map Prod.snd).toFinset
@[simp] lemma used_nil : used [] = ∅ := rfl
@[simp] lemma used_cons (r : Row) (p : Board) : used (r::p) = insert r.2 (used p) := by
  simp [used]

-- Rows are stored bottom first, and column labels start at zero.
def Good (s w : ℕ) : Board → Prop
| [] => True
| r::p => s ≤ r.1 ∧ r.1 ≤ w ∧ r.2 < r.1 ∧ r.2 ∉ used p ∧ Good s r.1 p
def oldCount (s : ℕ) : Board → ℕ
| [] => 0
| r::p => oldCount s p + if r.2 < s then 1 else 0
def newCount (s : ℕ) : Board → ℕ
| [] => 0
| r::p => newCount s p + if r.2 < s then 0 else 1

lemma good_mono {s w v : ℕ} {p : Board} (h : Good s w p) (hv : w ≤ v) : Good s v p := by
  cases p with
  | nil => trivial
  | cons r p =>
    rcases h with ⟨h1,h2,h3,h4,h5⟩
    exact ⟨h1,h2.trans hv,h3,h4,h5⟩

lemma good_bounds {s w : ℕ} {p : Board} (h : Good s w p) :
    ∀ r ∈ p, r.1 ≤ w ∧ r.2 < w := by
  induction p generalizing w with
  | nil => simp
  | cons r p ih =>
    rcases h with ⟨h1,h2,h3,h4,h5⟩
    intro x hx
    rcases List.mem_cons.mp hx with he | hm
    · subst x
      exact ⟨h2,h3.trans_le h2⟩
    · obtain ⟨H,K⟩ := ih h5 x hm
      exact ⟨H.trans h2,K.trans_le h2⟩

lemma used_subset {s w : ℕ} {p : Board} (h : Good s w p) :
    used p ⊆ range w := by
  intro j hj
  obtain ⟨r, hr, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
  subst j
  exact mem_range.mpr (good_bounds h r hr).2

lemma count_split (s : ℕ) (p : Board) :
    oldCount s p + newCount s p = p.length := by
  induction p with
  | nil => rfl
  | cons r p ih =>
    simp only [oldCount,newCount,List.length_cons]
    split <;> simp_all <;> omega

lemma used_card {s w : ℕ} {p : Board} (h : Good s w p) :
    (used p).card = p.length := by
  induction p generalizing w with
  | nil => simp
  | cons r p ih =>
    rcases h with ⟨h1,h2,h3,h4,h5⟩
    rw [used_cons, card_insert_of_notMem h4, ih h5, List.length_cons]

lemma old_card {s w : ℕ} {p : Board} (h : Good s w p) :
    ((used p) ∩ range s).card = oldCount s p := by
  induction p generalizing w with
  | nil => simp [oldCount]
  | cons r p ih =>
    rcases h with ⟨h1,h2,h3,h4,h5⟩
    rw [used_cons, oldCount]
    by_cases hj : r.2 < s
    · have eq : insert r.2 (used p) ∩ range s = insert r.2 ((used p) ∩ range s) := by
        ext x
        simp only [mem_inter,mem_insert,mem_range]
        by_cases hx : x=r.2 <;> simp_all
      rw [eq,card_insert_of_notMem (by simp [h4]),ih h5,if_pos hj]
    · have eq : insert r.2 (used p) ∩ range s = (used p) ∩ range s := by
        ext x
        simp only [mem_inter,mem_insert,mem_range]
        by_cases hx : x=r.2 <;> simp_all
      rw [eq,ih h5,if_neg hj,add_zero]

lemma new_card {s w : ℕ} {p : Board} (h : Good s w p) :
    ((used p) \ range s).card = newCount s p := by
  rw [card_sdiff,inter_comm,old_card h,used_card h,← count_split s p]
  omega

lemma old_le {s w : ℕ} {p : Board} (h : Good s w p) :
    oldCount s p ≤ s := by
  rw [← old_card h]
  simpa only [card_range] using (card_le_card (inter_subset_right : used p ∩ range s ⊆ range s))

lemma new_le {s w : ℕ} {p : Board} (h : Good s w p) :
    newCount s p ≤ w - s := by
  rw [← new_card h]
  apply le_trans (card_le_card (sdiff_subset_sdiff (used_subset h) (le_refl (range s))))
  by_cases hs : s ≤ w
  · rw [card_sdiff_of_subset (range_mono hs),card_range,card_range]
  · have hh : range w \ range s = ∅ := sdiff_eq_empty_iff_subset.mpr (range_mono (by omega))
    simp [hh]

def availOld (s : ℕ) (p : Board) : Finset ℕ := range s \ used p
def availNew (s w : ℕ) (p : Board) : Finset ℕ := (range w \ range s) \ used p
lemma oldAvail_card {s w : ℕ} {p : Board} (h : Good s w p) :
    (availOld s p).card = s - oldCount s p := by
  rw [availOld,card_sdiff,old_card h,card_range]

lemma newAvail_card {s w : ℕ} {p : Board} (h : Good s w p) (hs : s ≤ w) :
    (availNew s w p).card = w - s - newCount s p := by
  have he : (range w \ range s) ∩ used p = used p \ range s := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun H => ⟨⟨used_subset h H.1, H.2⟩, H.1⟩⟩
  rw [availNew,card_sdiff,inter_comm,he,new_card h,card_sdiff_of_subset (range_mono hs),card_range,card_range]
end
end WQ

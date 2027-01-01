import Descents
import Mathlib.Data.List.Perm.Subperm

namespace CyclicParity

theorem below_le_length (a : ℕ) (l : List ℕ) : below a l≤l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [below_cons,List.length_cons]
    split <;> omega

theorem below_lt_length_of_mem {a : ℕ} {l : List ℕ} (h : a∈l) :
    below a l<l.length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [below_cons,lt_self_iff_false,if_false,Nat.zero_add,List.length_cons]
      have H := below_le_length a l
      omega
    · have H := ih h
      simp only [below_cons,List.length_cons]
      split <;> omega

theorem below_mono {a b : ℕ} (hab : a≤b) (l : List ℕ) :
    below a l≤below b l := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [below_cons]
    have H : (if c<a then 1 else 0) ≤ (if c<b then 1 else 0) := by
      split <;> split <;> omega
    omega

theorem below_strict_of_mem {a b : ℕ} {l : List ℕ} (hab : a<b) (ha : a∈l) :
    below a l<below b l := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · simp [hab]
      have H := below_mono hab.le l
      omega
    · have H := ih h
      simp only [below_cons]
      split <;> split <;> omega

/-- Rank in the finite set of letters, with ranks numbered 1 through n. -/
def rankOf (u : List ℕ) (a : ℕ) : ℕ := 1+below a u

def ranked (u : List ℕ) : List ℕ := u.map (rankOf u)

theorem rank_preserves (u : List ℕ) {a b : ℕ} (ha : a∈u) (_hb : b∈u) :
    rankOf u a < rankOf u b ↔ a<b := by
  unfold rankOf
  constructor
  · intro h
    by_contra hn
    have H := below_mono (Nat.le_of_not_lt hn) u
    omega
  · intro h
    have H := below_strict_of_mem h ha
    omega

theorem ranked_nodup (u : List ℕ) (h : u.Nodup) : (ranked u).Nodup := by
  apply h.map_on
  intro a ha b hb E
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have H := (rank_preserves u ha hb).mpr hl
    omega
  · have H := (rank_preserves u hb ha).mpr hl
    omega

@[simp] theorem ranked_length (u : List ℕ) : (ranked u).length=u.length := by simp [ranked]

theorem ranked_perm (u : List ℕ) (h : u.Nodup) :
    (ranked u).Perm (List.range' 1 u.length) := by
  apply List.Subperm.perm_of_length_le
  · apply (ranked_nodup u h).subperm
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    rw [List.mem_range'_1]
    have H := below_lt_length_of_mem hb
    unfold rankOf
    omega
  · simp

theorem ranked_descWord (u : List ℕ) : descWord (ranked u)=descWord u :=
  descWord_order_invariant (rankOf u) u (fun a ha b hb => rank_preserves u ha hb)

theorem ranked_stat {α : Type*} {s : List ℕ→α} (hs : CyclicStatistic s)
    (u : List ℕ) (hu : u.Nodup) : s (ranked u)=s u :=
  hs.2 u hu (rankOf u) (fun a ha b hb => rank_preserves u ha hb)

end CyclicParity

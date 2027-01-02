import Core
namespace RationalSeq
def hits (z : C) (t : ℕ) := ((Finset.range t).filter fun j => z j=true).card
lemma hits_le (z : C) (t : ℕ) : hits z t ≤ t :=
  (Finset.card_filter_le _ _).trans (by simp)
lemma hits_succ (z : C) (t : ℕ) :
    hits z (t+1) = hits z t + if z t then 1 else 0 := by
  cases h : z t <;> simp [hits,Finset.range_add_one,Finset.filter_insert,h]
lemma hits_mono (z : C) : Monotone (hits z) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [hits_succ]
  exact Nat.le_add_right _ _
lemma hit_inj {z : C} {t u : ℕ} (ht : z t = true) (hu : z u = true)
    (he : hits z t = hits z u) : t = u := by
  rcases lt_trichotomy t u with h|h|h
  · have a := hits_mono z (show t+1 ≤ u from h)
    rw [hits_succ,ht] at a
    simp at a
    omega
  · exact h
  · have a := hits_mono z (show u+1 ≤ t from h)
    rw [hits_succ,hu] at a
    simp at a
    omega
lemma next_hit {z : C} (hz : ¬FiniteBits z) (n : ℕ) :
    ∃ t, z t = true ∧ hits z t = hits z n := by
  classical
  have h : ∃ t, n ≤ t ∧ z t = true := by
    by_contra hn
    apply hz
    exact (Set.finite_Iio n).subset fun t ht => lt_of_not_ge fun he => hn ⟨t,he,ht⟩
  refine ⟨Nat.find h,(Nat.find_spec h).2,?_⟩
  suffices ∀ m, n ≤ m → m ≤ Nat.find h → hits z m = hits z n from
    this _ (Nat.find_spec h).1 le_rfl
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ m hm ih =>
    intro he
    have h0 : z m ≠ true := fun h1 => Nat.find_min h (show m < Nat.find h from he) ⟨hm,h1⟩
    rw [hits_succ,ih (Nat.le_of_succ_le he),if_neg h0,Nat.add_zero]
lemma hit_exists {z : C} (hz : ¬FiniteBits z) (j : ℕ) :
    ∃ t, z t=true ∧ hits z t=j := by
  induction j with
  | zero => simpa [hits] using next_hit hz 0
  | succ j ih =>
    obtain ⟨t,ht,he⟩ := ih
    obtain ⟨u,hu,h⟩ := next_hit hz (t+1)
    exact ⟨u,hu,by simpa [hits_succ,ht,he] using h⟩
end RationalSeq

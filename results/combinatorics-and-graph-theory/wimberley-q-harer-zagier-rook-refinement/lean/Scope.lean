import Closed
namespace WQ
open Finset
noncomputable section
-- Direct original (r,t,s,k) parameterization, including infeasible k.
def literal (r t s k : ℕ) : Finset Board := by
  classical
  exact (boundedLists (s+t) r).filter (fun p => Good s (s+t) p ∧ oldCount s p=k)

lemma literal_iff {r t s k : ℕ} {p : Board} :
    p ∈ literal r t s k ↔ Good s (s+t) p ∧ p.length=r ∧ oldCount s p=k := by
  classical
  rw [literal,mem_filter]
  constructor
  · intro h
    exact ⟨h.2.1,(boundedLists_iff.mp h.1).1,h.2.2⟩
  · rintro ⟨hg,hr,hk⟩
    exact ⟨boundedLists_iff.mpr ⟨hr,good_bounds hg⟩,hg,hk⟩

lemma literal_eq {r t s k : ℕ} (hk : k≤r) :
    literal r t s k = placements s t (r-k) k := by
  ext p
  rw [literal_iff,placements_iff]
  have H := count_split s p
  constructor
  · rintro ⟨hg,hr,hc⟩
    exact ⟨hg,by omega,hc⟩
  · rintro ⟨hg,hb,hc⟩
    exact ⟨hg,by omega,hc⟩

lemma infeasible {r t s k : ℕ} (h : ¬ (k≤r ∧ k≤s ∧ r-k≤t)) :
    literal r t s k = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hg,hr,hk⟩ := literal_iff.mp hp
  have H := count_split s p
  have Ho := old_le hg
  have Hn := new_le hg
  rw [hr,hk] at H
  rw [hk] at Ho
  exact h ⟨by omega,Ho,by omega⟩

def Wlit (q : ℝ) (r t s k : ℕ) : ℝ :=
  ∑ p ∈ literal r t s k, q^(uncancelled p + area p - (r+1).choose 2)

lemma Wlit_wt (q : ℝ) (r t s k : ℕ) :
    Wlit q r t s k = ∑ p ∈ literal r t s k, wt q p := by
  unfold Wlit
  apply sum_congr rfl
  intro p hp
  obtain ⟨hg,hr,hk⟩ := literal_iff.mp hp
  have H := cost_eq hg
  rw [hr] at H
  have H' : uncancelled p+area p-(r+1).choose 2 = cost p := by omega
  rw [H',wt]

lemma Wlit_closed {q : ℝ} (hq : 0<q) (hu : q<1) (r t s k : ℕ)
    (hk : k≤r) (hs : k≤s) (ht : r-k≤t) :
    Wlit q r t s k = P q s (r-k) k * F q (t-(r-k)) (r-k) k := by
  rw [Wlit_wt,literal_eq hk,← W_closed hq hu s (t-(r-k)) (r-k) k hs,W]
  rw [Nat.sub_add_cancel ht]

lemma Wlit_zero (q : ℝ) (r t s k : ℕ) (h : ¬ (k≤r ∧ k≤s ∧ r-k≤t)) :
    Wlit q r t s k = 0 := by
  simp [Wlit,infeasible h]

lemma literal_square {s n k : ℕ} (hk : k≤n) :
    Wlit q n n s k = Wsquare q s n k := by
  rw [Wlit_wt,literal_eq hk,Wsquare]
end
end WQ

import Capacity
import Mathlib.Data.Finset.Option
import Mathlib.Analysis.SpecificLimits.Basic
open Finset Filter Topology
open scoped ENNReal
namespace EPPF
variable (s : ℕ → Option ℕ)
def atomSeen (n : ℕ) := eraseNone ((range n).image s)
def dustSeen (n : ℕ) := (range n).filter (fun i => s i = none)
def blocksSeen (n : ℕ) := (atomSeen s n).card + (dustSeen s n).card
lemma atom_mem (n j : ℕ) : j ∈ atomSeen s n ↔ ∃ i < n, s i = some j := by
  simp [atomSeen]
lemma growth (w : ℕ → ℝ≥0∞) (d : ℝ≥0∞) (hw : Antitone w)
    (seen : ∀ j, 0 < w j → ∃ i, s i = some j)
    (realized : ∀ i j, s i = some j → 0 < w j)
    (nodust : d = 0 → ∀ i, s i ≠ none)
    (many : 0 < d → Tendsto (fun n => (dustSeen s n).card) atTop atTop) :
    Tendsto (blocksSeen s) atTop atTop ↔ 0 < d ∨ ∀ k, capacity w k := by
  constructor
  · intro h
    by_cases hd : 0 < d
    · exact Or.inl hd
    right
    intro k j _
    obtain ⟨n,hn⟩ := (tendsto_atTop.1 h (j+1)).exists
    have he : dustSeen s n = ∅ := by
      ext i
      simp [dustSeen,nodust (le_antisymm (le_of_not_gt hd) bot_le) i]
    rw [blocksSeen,he,card_empty,add_zero] at hn
    by_contra bad
    have sub : atomSeen s n ⊆ range j := by
      intro x hx
      obtain ⟨i,_,hi⟩ := (atom_mem s n x).mp hx
      exact mem_range.mpr (lt_of_not_ge (fun hle => bad ((realized i x hi).trans_le (hw hle))))
    have hc := card_le_card sub
    rw [card_range] at hc
    omega
  · rintro (hd|hc)
    · apply tendsto_atTop.2
      intro k
      filter_upwards [tendsto_atTop.1 (many hd) k] with n hn
      exact hn.trans (Nat.le_add_left _ _)
    have subs (k : ℕ) : ∀ᶠ n in atTop, range k ⊆ atomSeen s n := by
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨i,hi⟩ := seen k (hc (k+1) k (Nat.lt_succ_self _))
        filter_upwards [ih,eventually_gt_atTop i] with n hn hni
        rw [range_add_one]
        exact insert_subset_iff.mpr ⟨(atom_mem s n k).mpr ⟨i,hni,hi⟩,hn⟩
    apply tendsto_atTop.2
    intro k
    filter_upwards [subs k] with n hn
    have b := card_le_card hn
    rw [card_range] at b
    exact b.trans (Nat.le_add_right _ _)

lemma dust_rate {p : ℝ} (single : ∀ i j, s i = some j → j = 0)
    (h : Tendsto (fun n => ((dustSeen s n).card : ℝ) / n) atTop (𝓝 p)) :
    Tendsto (fun n => (blocksSeen s n : ℝ) / n) atTop (𝓝 p) := by
  have ha : Tendsto (fun n => ((atomSeen s n).card : ℝ) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat (fun n => by positivity) ?_
    intro n
    have sub : atomSeen s n ⊆ ({0} : Finset ℕ) := by
      intro j hj
      obtain ⟨i,_,hi⟩ := (atom_mem s n j).mp hj
      exact mem_singleton.mpr (single i j hi)
    have hc := card_le_card sub
    rw [card_singleton] at hc
    exact div_le_div_of_nonneg_right (by simpa only [Nat.cast_one] using (Nat.cast_le.mpr hc : ((atomSeen s n).card : ℝ) ≤ (1 : ℕ))) (by positivity)
  simpa only [blocksSeen,Nat.cast_add,add_div,zero_add] using ha.add h
end EPPF

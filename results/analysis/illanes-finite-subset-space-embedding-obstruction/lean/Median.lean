import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Ring.Real

open BigOperators
namespace IllanesObstruction
noncomputable section

/-- Strictly below / strictly above a real number in a tuple of odd length. -/
def below (r : ℕ) (z : Fin (2*r+1) → ℝ) (a : ℝ) : Finset (Fin (2*r+1)) :=
  Finset.univ.filter (fun i => z i < a)
def above (r : ℕ) (z : Fin (2*r+1) → ℝ) (a : ℝ) : Finset (Fin (2*r+1)) :=
  Finset.univ.filter (fun i => a < z i)
def atMost (r : ℕ) (z : Fin (2*r+1) → ℝ) (a : ℝ) : Finset (Fin (2*r+1)) :=
  Finset.univ.filter (fun i => z i ≤ a)

def IsMedian (r : ℕ) (z : Fin (2*r+1) → ℝ) (a : ℝ) : Prop :=
  (below r z a).card ≤ r ∧ (above r z a).card ≤ r

/-- Attained values at which at least r+1 coordinates have value ≤ that
value. The set is nonempty since the maximum attained value belongs. -/
def candidates (r : ℕ) (z : Fin (2*r+1) → ℝ) : Finset ℝ :=
  (Finset.univ.image z).filter (fun a => r+1 ≤ (atMost r z a).card)

theorem candidates_nonempty (r : ℕ) (z : Fin (2*r+1) → ℝ) :
    (candidates r z).Nonempty := by
  classical
  have hn : (Finset.univ : Finset (Fin (2*r+1))).Nonempty := Finset.univ_nonempty
  have hi : (Finset.univ.image z).Nonempty := hn.image z
  let a := (Finset.univ.image z).max' hi
  have hamem : a ∈ Finset.univ.image z := Finset.max'_mem _ _
  have hall : atMost r z a = Finset.univ := by
    ext i
    simp [atMost]
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  refine ⟨a,Finset.mem_filter.mpr ⟨hamem,?_⟩⟩
  rw [hall,Finset.card_univ,Fintype.card_fin]
  omega

def median (r : ℕ) (z : Fin (2*r+1) → ℝ) : ℝ :=
  (candidates r z).min' (candidates_nonempty r z)

theorem median_mem (r : ℕ) (z : Fin (2*r+1) → ℝ) :
    median r z ∈ candidates r z := Finset.min'_mem _ _

theorem median_attained (r : ℕ) (z : Fin (2*r+1) → ℝ) :
    ∃ i, z i = median r z := by
  have h := Finset.mem_filter.mp (median_mem r z)
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h.1
  exact ⟨i,hi⟩

theorem median_atMost (r : ℕ) (z : Fin (2*r+1) → ℝ) :
    r+1 ≤ (atMost r z (median r z)).card := (Finset.mem_filter.mp (median_mem r z)).2

theorem median_below (r : ℕ) (z : Fin (2*r+1) → ℝ) :
    (below r z (median r z)).card ≤ r := by
  classical
  by_contra hn
  have hc : r+1 ≤ (below r z (median r z)).card := by omega
  have hne : (below r z (median r z)).Nonempty := Finset.card_pos.mp (by omega)
  let L := (below r z (median r z)).image z
  have hL : L.Nonempty := hne.image z
  let a := L.max' hL
  have haL : a ∈ L := Finset.max'_mem _ _
  obtain ⟨j,hj,hja⟩ := Finset.mem_image.mp haL
  have hjlt : z j < median r z := (Finset.mem_filter.mp hj).2
  have halt : a < median r z := by rwa [hja] at hjlt
  have hsub : below r z (median r z) ⊆ atMost r z a := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    exact Finset.le_max' L (z i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  have hcard := Finset.card_le_card hsub
  have hamem : a ∈ candidates r z := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hja⟩,?_⟩
    omega
  have hle : median r z ≤ a := Finset.min'_le _ _ hamem
  exact (not_le_of_gt halt) hle

theorem median_above (r : ℕ) (z : Fin (2*r+1) → ℝ) :
    (above r z (median r z)).card ≤ r := by
  classical
  have hp := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (p := fun i : Fin (2*r+1) => z i ≤ median r z)
  have hsum : (atMost r z (median r z)).card + (above r z (median r z)).card = 2*r+1 := by
    simpa [atMost, above, not_le] using hp
  have ha := median_atMost r z
  omega

theorem median_isMedian (r : ℕ) (z : Fin (2*r+1) → ℝ) :
    IsMedian r z (median r z) := ⟨median_below r z, median_above r z⟩

/-- A median on the coordinatewise smaller tuple is no larger. The
pigeonhole proof also proves uniqueness. -/
theorem median_prop_mono {r : ℕ} {z z' : Fin (2*r+1) → ℝ} {a b : ℝ}
    (ha : IsMedian r z a) (hb : IsMedian r z' b)
    (h : ∀ i, z i ≤ z' i) : a ≤ b := by
  classical
  by_contra hn
  have hab : b < a := lt_of_not_ge hn
  have hcov : (Finset.univ : Finset (Fin (2*r+1))) ⊆ below r z a ∪ above r z' b := by
    intro i _
    by_cases hi : z i < a
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    · have h' : b < z' i := hab.trans_le ((le_of_not_gt hi).trans (h i))
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))
  have h1 := Finset.card_le_card hcov
  have h2 := Finset.card_union_le (below r z a) (above r z' b)
  rw [Finset.card_univ,Fintype.card_fin] at h1
  rcases ha with ⟨ha,_⟩
  rcases hb with ⟨_,hb⟩
  omega

theorem median_unique {r : ℕ} {z : Fin (2*r+1) → ℝ} {a : ℝ}
    (h : IsMedian r z a) : a = median r z :=
  le_antisymm (median_prop_mono h (median_isMedian r z) (fun _ => le_rfl))
    (median_prop_mono (median_isMedian r z) h (fun _ => le_rfl))

theorem median_mono {r : ℕ} {z z' : Fin (2*r+1) → ℝ} (h : ∀ i, z i ≤ z' i) :
    median r z ≤ median r z' :=
  median_prop_mono (median_isMedian r z) (median_isMedian r z') h

theorem median_neg (r : ℕ) (z : Fin (2*r+1) → ℝ) :
    median r (-z) = -median r z := by
  apply Eq.symm
  apply median_unique
  have h := median_isMedian r z
  rcases h with ⟨hl,hu⟩
  exact ⟨by simpa [below,above] using hu, by simpa [below,above] using hl⟩

theorem median_translate (r : ℕ) (z : Fin (2*r+1) → ℝ) (c : ℝ) :
    median r (fun i => z i+c) = median r z+c := by
  apply Eq.symm
  apply median_unique
  simpa [IsMedian, below, above] using median_isMedian r z

theorem median_lipschitz (r : ℕ) : LipschitzWith 1 (median r) := by
  apply LipschitzWith.of_dist_le_mul
  intro z z'
  have hbound (i : Fin (2*r+1)) : |z i-z' i| ≤ dist z z' := by
    simpa only [Real.dist_eq] using dist_le_pi_dist z z' i
  have hle : median r z ≤ median r z'+dist z z' := by
    rw [← median_translate r z']
    apply median_mono
    intro i
    have hh := le_trans (le_abs_self (z i-z' i)) (hbound i)
    linarith
  have hge : median r z' ≤ median r z+dist z z' := by
    rw [← median_translate r z]
    apply median_mono
    intro i
    have hh := le_trans (neg_le_abs (z i-z' i)) (hbound i)
    linarith
  simpa [Real.dist_eq] using (abs_le.mpr ⟨by linarith, by linarith⟩ :
    |median r z-median r z'| ≤ dist z z')

theorem median_continuous (r : ℕ) : Continuous (median r) :=
  (median_lipschitz r).continuous

def splitSize (r : ℕ) (z : Fin (2*r+1) → ℝ) (i : Fin (2*r+1)) : ℝ :=
  max (z i-median r z) 0

theorem splitSize_nonneg (r : ℕ) (z : Fin (2*r+1) → ℝ) (i : Fin (2*r+1)) :
    0 ≤ splitSize r z i := le_max_right _ _

theorem splitSize_pos_iff (r : ℕ) (z : Fin (2*r+1) → ℝ) (i : Fin (2*r+1)) :
    0 < splitSize r z i ↔ median r z < z i := by
  unfold splitSize
  simp

/-- A coordinate cannot be split both at z and at its antipode. -/
theorem splitSize_antipodal_disjoint (r : ℕ) (z : Fin (2*r+1) → ℝ)
    (i : Fin (2*r+1)) :
    ¬ (0 < splitSize r z i ∧ 0 < splitSize r (-z) i) := by
  rintro ⟨h,h'⟩
  rw [splitSize_pos_iff] at h h'
  rw [median_neg] at h'
  simp only [Pi.neg_apply] at h'
  linarith

theorem splitSize_card (r : ℕ) (z : Fin (2*r+1) → ℝ) :
    (Finset.univ.filter (fun i => 0 < splitSize r z i)).card ≤ r := by
  simpa [above, splitSize_pos_iff] using median_above r z

theorem splitSize_bound (r : ℕ) (z : Fin (2*r+1) → ℝ) (i : Fin (2*r+1))
    (h : ∀ j, |z j| ≤ 1) : splitSize r z i ≤ 2 := by
  obtain ⟨j,hj⟩ := median_attained r z
  have hi := abs_le.mp (h i)
  have hj' := abs_le.mp (h j)
  unfold splitSize
  rw [← hj]
  exact max_le (by linarith) (by norm_num)

theorem splitSize_continuous (r : ℕ) (i : Fin (2*r+1)) :
    Continuous (fun z : Fin (2*r+1) → ℝ => splitSize r z i) :=
  ((continuous_apply i).sub (median_continuous r)).max continuous_const

theorem splitSize_equal_neg_zero (r : ℕ) (z : Fin (2*r+1) → ℝ)
    (hs : ∑ i, z i = 0) (h : ∀ i, splitSize r z i = splitSize r (-z) i) :
    z = 0 := by
  have hall (i : Fin (2*r+1)) : z i = median r z := by
    have hi := h i
    unfold splitSize at hi
    rw [median_neg] at hi
    simp only [Pi.neg_apply] at hi
    by_cases hle : z i ≤ median r z
    · rw [max_eq_right (sub_nonpos.mpr hle)] at hi
      have hh := le_max_left (-z i - -median r z) 0
      linarith
    · have hle' : median r z ≤ z i := le_of_lt (lt_of_not_ge hle)
      rw [max_eq_right (by linarith : -z i - -median r z ≤ 0)] at hi
      have hh := le_max_left (z i-median r z) 0
      linarith
  have hsum : ((2*r+1 : ℕ) : ℝ)*median r z = 0 := by
    simpa [hall, Finset.sum_const, nsmul_eq_mul] using hs
  have hm : median r z = 0 := (mul_eq_zero.mp hsum).resolve_left (by positivity)
  funext i
  simpa [hm] using hall i

#print axioms median_lipschitz
#print axioms splitSize_antipodal_disjoint
#print axioms splitSize_card
#print axioms splitSize_equal_neg_zero
end
end IllanesObstruction


import FiniteSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Group.Constructions

open Set Metric BigOperators
namespace IllanesObstruction
noncomputable section

def spacing (k : ℕ) : ℝ := ((k : ℝ)+1)⁻¹
def eps (k : ℕ) : ℝ := spacing k/10
def center (k : ℕ) (i : Fin k) : ℝ := ((i.val : ℝ)+1)*spacing k
def zone (k : ℕ) (i : Fin k) : Set ℝ :=
  Icc (center k i-3*eps k) (center k i+3*eps k)

theorem spacing_pos (k : ℕ) : 0 < spacing k := by unfold spacing; positivity
theorem eps_pos (k : ℕ) : 0 < eps k := by unfold eps; have h := spacing_pos k; positivity
theorem spacing_mul (k : ℕ) : ((k:ℝ)+1)*spacing k = 1 := by
  unfold spacing
  exact mul_inv_cancel₀ (by positivity)

theorem zone_subset (k : ℕ) (i : Fin k) : zone k i ⊆ Ioo (0:ℝ) 1 := by
  intro t ht
  rcases ht with ⟨hl,hu⟩
  have hp := spacing_pos k
  have hm := spacing_mul k
  have hi : (i.val:ℝ) ≤ (k:ℝ)-1 := by
    have h : i.val+1 ≤ k := Nat.succ_le_of_lt i.isLt
    have h' : (i.val : ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast h
    linarith
  have hin : 0 ≤ (i.val:ℝ) := by positivity
  have h1 := mul_nonneg hin hp.le
  have h2 := mul_le_mul_of_nonneg_right hi hp.le
  unfold center eps at hl hu
  exact ⟨by nlinarith, by nlinarith⟩

theorem zone_separated {k : ℕ} (i j : Fin k) (hij : i.val < j.val) :
    center k i+3*eps k < center k j-3*eps k := by
  have hs : ((i.val:ℝ)+1) ≤ j.val := by
    exact_mod_cast Nat.succ_le_of_lt hij
  have hp := spacing_pos k
  have hh := mul_le_mul_of_nonneg_right hs hp.le
  unfold center eps
  nlinarith

theorem zone_disjoint {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    Disjoint (zone k i) (zone k j) := by
  rw [Set.disjoint_left]
  intro t hi hj
  have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hn with h | h
  · have hh := zone_separated i j h
    linarith [hi.2,hj.1]
  · have hh := zone_separated j i h
    linarith [hj.2,hi.1]

def lo (k : ℕ) (w g : Fin k → ℝ) (i : Fin k) : ℝ :=
  center k i+eps k*w i-eps k*g i
def hi (k : ℕ) (w g : Fin k → ℝ) (i : Fin k) : ℝ :=
  center k i+eps k*w i+eps k*g i
def cluster (k : ℕ) (w g : Fin k → ℝ) (i : Fin k) : Finset ℝ :=
  {lo k w g i,hi k w g i}
def cloud (k : ℕ) (w g : Fin k → ℝ) : Finset ℝ :=
  Finset.univ.biUnion (cluster k w g)

/-- The parameter set of bounded centers and nonnegative half-diameters. -/
def Admissible (k : ℕ) (w g : Fin k → ℝ) : Prop :=
  (∀ i, |w i| ≤ 1) ∧ (∀ i, 0 ≤ g i ∧ g i ≤ 2)

theorem lo_zone (k : ℕ) {w g : Fin k → ℝ} (h : Admissible k w g) (i : Fin k) :
    lo k w g i ∈ zone k i := by
  have hw := abs_le.mp (h.1 i)
  have hg := h.2 i
  have he := (eps_pos k).le
  have h1 := mul_le_mul_of_nonneg_left hw.1 he
  have h2 := mul_le_mul_of_nonneg_left hw.2 he
  have h3 := mul_le_mul_of_nonneg_left hg.1 he
  have h4 := mul_le_mul_of_nonneg_left hg.2 he
  change center k i-3*eps k ≤ lo k w g i ∧ lo k w g i ≤ center k i+3*eps k
  unfold lo
  constructor <;> nlinarith

theorem hi_zone (k : ℕ) {w g : Fin k → ℝ} (h : Admissible k w g) (i : Fin k) :
    hi k w g i ∈ zone k i := by
  have hw := abs_le.mp (h.1 i)
  have hg := h.2 i
  have he := (eps_pos k).le
  have h1 := mul_le_mul_of_nonneg_left hw.1 he
  have h2 := mul_le_mul_of_nonneg_left hw.2 he
  have h3 := mul_le_mul_of_nonneg_left hg.1 he
  have h4 := mul_le_mul_of_nonneg_left hg.2 he
  change center k i-3*eps k ≤ hi k w g i ∧ hi k w g i ≤ center k i+3*eps k
  unfold hi
  constructor <;> nlinarith

theorem cluster_zone (k : ℕ) {w g : Fin k → ℝ} (h : Admissible k w g) (i : Fin k) :
    (↑(cluster k w g i) : Set ℝ) ⊆ zone k i := by
  intro t ht
  rcases Finset.mem_insert.mp ht with he | he
  · subst t
    exact lo_zone k h i
  · have he' : t = hi k w g i := Finset.mem_singleton.mp he
    subst t
    exact hi_zone k h i

theorem cluster_disjoint (k : ℕ) {w g : Fin k → ℝ} (h : Admissible k w g) :
    Pairwise (fun i j : Fin k => Disjoint (cluster k w g i) (cluster k w g j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro t hi hj
  exact Set.disjoint_left.mp (zone_disjoint hij) (cluster_zone k h i hi) (cluster_zone k h j hj)

theorem cluster_card (k : ℕ) (w g : Fin k → ℝ) (i : Fin k) (hg : 0 ≤ g i) :
    (cluster k w g i).card = 1+(if 0 < g i then 1 else 0) := by
  classical
  by_cases hp : 0 < g i
  · have hlt : lo k w g i < hi k w g i := by
      unfold lo hi
      have hh := mul_pos (eps_pos k) hp
      linarith
    have hn := ne_of_lt hlt
    simp [cluster,hn,hp]
  · have hz : g i = 0 := by linarith
    have he : lo k w g i = hi k w g i := by simp [lo,hi,hz]
    simp [cluster,he,hp]

theorem cloud_card (k : ℕ) {w g : Fin k → ℝ} (h : Admissible k w g) :
    (cloud k w g).card = k+(Finset.univ.filter (fun i => 0 < g i)).card := by
  classical
  have hd : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (cluster k w g) := by
    intro i hi j hj hij
    exact cluster_disjoint k h hij
  unfold cloud
  rw [Finset.card_biUnion hd]
  simp_rw [cluster_card k w g _ (h.2 _).1]
  rw [Finset.sum_add_distrib]
  simp

theorem cloud_nonempty (k : ℕ) (hk : 0 < k) (w g : Fin k → ℝ) :
    (cloud k w g).Nonempty := by
  let i : Fin k := ⟨0,hk⟩
  refine ⟨lo k w g i,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩⟩
  simp [cluster]

theorem cloud_subset (k : ℕ) {w g : Fin k → ℝ} (h : Admissible k w g) :
    (↑(cloud k w g) : Set ℝ) ⊆ Icc (0:ℝ) 1 := by
  intro t ht
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
  have hh := zone_subset k i (cluster_zone k h i hi)
  exact ⟨hh.1.le, hh.2.le⟩

/-- Recover cluster i by intersecting the cloud with its disjoint zone. -/
theorem recover_cluster (k : ℕ) {w g : Fin k → ℝ} (h : Admissible k w g) (i : Fin k) :
    ((by classical exact (cloud k w g).filter (fun t => t ∈ zone k i)) : Finset ℝ) = cluster k w g i := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨hcloud,hzone⟩ := Finset.mem_filter.mp ht
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hcloud
    have hzj := cluster_zone k h j hj
    have he : i=j := by
      by_contra hn
      exact Set.disjoint_left.mp (zone_disjoint hn) hzone hzj
    subst j
    exact hj
  · intro ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ht⟩,
      cluster_zone k h i ht⟩

/-- Equality of two unordered pairs of ordered endpoints forces equality
of midpoint and half-diameter, even if a pair collapses to a singleton. -/
theorem cluster_inject (k : ℕ) (w g w' g' : Fin k → ℝ) (i : Fin k)
    (hg : 0 ≤ g i) (hg' : 0 ≤ g' i)
    (heq : cluster k w g i = cluster k w' g' i) :
    w i = w' i ∧ g i = g' i := by
  have ep := eps_pos k
  have hle : lo k w g i ≤ hi k w g i := by
    unfold lo hi
    nlinarith [mul_nonneg ep.le hg]
  have hle' : lo k w' g' i ≤ hi k w' g' i := by
    unfold lo hi
    nlinarith [mul_nonneg ep.le hg']
  have hlo : lo k w g i = lo k w' g' i := by
    apply le_antisymm
    · have hmem : lo k w' g' i ∈ cluster k w g i := by rw [heq]; simp [cluster]
      rcases Finset.mem_insert.mp hmem with h | h
      · linarith
      · have hh := Finset.mem_singleton.mp h
        linarith
    · have hmem : lo k w g i ∈ cluster k w' g' i := by rw [← heq]; simp [cluster]
      rcases Finset.mem_insert.mp hmem with h | h
      · linarith
      · have hh := Finset.mem_singleton.mp h
        linarith
  have hhi : hi k w g i = hi k w' g' i := by
    apply le_antisymm
    · have hmem : hi k w g i ∈ cluster k w' g' i := by rw [← heq]; simp [cluster]
      rcases Finset.mem_insert.mp hmem with h | h
      · linarith
      · have hh := Finset.mem_singleton.mp h
        linarith
    · have hmem : hi k w' g' i ∈ cluster k w g i := by rw [heq]; simp [cluster]
      rcases Finset.mem_insert.mp hmem with h | h
      · linarith
      · have hh := Finset.mem_singleton.mp h
        linarith
  unfold lo at hlo
  unfold hi at hhi
  have h1 : eps k*(w i-w' i) = 0 := by linarith
  have h2 : eps k*(g i-g' i) = 0 := by linarith
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ep.ne'),
    sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ep.ne')⟩

theorem cloud_parameters (k : ℕ) {w g w' g' : Fin k → ℝ}
    (h : Admissible k w g) (h' : Admissible k w' g')
    (heq : cloud k w g = cloud k w' g') : w=w' ∧ g=g' := by
  have hp (i : Fin k) : w i=w' i ∧ g i=g' i := by
    have he : cluster k w g i=cluster k w' g' i := by
      rw [← recover_cluster k h i,← recover_cluster k h' i,heq]
    exact cluster_inject k w g w' g' i (h.2 i).1 (h'.2 i).1 he
  exact ⟨funext (fun i => (hp i).1),funext (fun i => (hp i).2)⟩

theorem lo_dist_le (k : ℕ) (w g w' g' : Fin k → ℝ) (i : Fin k) :
    dist (lo k w g i) (lo k w' g' i) ≤ eps k*(|w i-w' i|+|g i-g' i|) := by
  rw [Real.dist_eq]
  have he : lo k w g i-lo k w' g' i =
      eps k*((w i-w' i)-(g i-g' i)) := by unfold lo; ring
  rw [he,abs_mul,abs_of_pos (eps_pos k)]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (eps_pos k).le

theorem hi_dist_le (k : ℕ) (w g w' g' : Fin k → ℝ) (i : Fin k) :
    dist (hi k w g i) (hi k w' g' i) ≤ eps k*(|w i-w' i|+|g i-g' i|) := by
  rw [Real.dist_eq]
  have he : hi k w g i-hi k w' g' i =
      eps k*((w i-w' i)+(g i-g' i)) := by unfold hi; ring
  rw [he,abs_mul,abs_of_pos (eps_pos k)]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (eps_pos k).le

/-- Like-signed endpoints can be matched even when a pair collapses. -/
theorem cloud_hausdorff_le_of_bound (k : ℕ) (w g w' g' : Fin k → ℝ) (R : ℝ)
    (hR : 0 ≤ R) (hR' : ∀ i, |w i-w' i|+|g i-g' i| ≤ R) :
    hausdorffDist (cloud k w g : Set ℝ) (cloud k w' g' : Set ℝ) ≤ eps k*R := by
  have hbound (i : Fin k) :
      eps k*(|w i-w' i|+|g i-g' i|) ≤ eps k*R :=
    mul_le_mul_of_nonneg_left (hR' i) (eps_pos k).le
  have h1 : ∀ t ∈ (cloud k w g : Set ℝ), ∃ y ∈ (cloud k w' g' : Set ℝ),
      dist t y ≤ eps k*R := by
    intro t ht
    obtain ⟨i,_,hi'⟩ := Finset.mem_biUnion.mp ht
    rcases Finset.mem_insert.mp hi' with he | he
    · subst t
      refine ⟨lo k w' g' i,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩,
        (lo_dist_le k w g w' g' i).trans (hbound i)⟩
      simp [cluster]
    · have hh := Finset.mem_singleton.mp he
      subst t
      refine ⟨hi k w' g' i,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩,
        (hi_dist_le k w g w' g' i).trans (hbound i)⟩
      simp [cluster]
  have h2 : ∀ t ∈ (cloud k w' g' : Set ℝ), ∃ y ∈ (cloud k w g : Set ℝ),
      dist t y ≤ eps k*R := by
    intro t ht
    obtain ⟨i,_,hi'⟩ := Finset.mem_biUnion.mp ht
    rcases Finset.mem_insert.mp hi' with he | he
    · subst t
      refine ⟨lo k w g i,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩,?_⟩
      · simp [cluster]
      · rw [dist_comm]; exact (lo_dist_le k w g w' g' i).trans (hbound i)
    · have hh := Finset.mem_singleton.mp he
      subst t
      refine ⟨hi k w g i,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩,?_⟩
      · simp [cluster]
      · rw [dist_comm]; exact (hi_dist_le k w g w' g' i).trans (hbound i)
  exact hausdorffDist_le_of_mem_dist (mul_nonneg (eps_pos k).le hR) h1 h2

theorem cloud_hausdorff_le (k : ℕ) (w g w' g' : Fin k → ℝ) :
    hausdorffDist (cloud k w g : Set ℝ) (cloud k w' g' : Set ℝ) ≤
      eps k*(dist w w'+dist g g') := by
  have hw (i : Fin k) : |w i-w' i| ≤ dist w w' := by
    simpa only [Real.dist_eq] using dist_le_pi_dist w w' i
  have hg (i : Fin k) : |g i-g' i| ≤ dist g g' := by
    simpa only [Real.dist_eq] using dist_le_pi_dist g g' i
  exact cloud_hausdorff_le_of_bound k w g w' g' _ (add_nonneg dist_nonneg dist_nonneg)
    (fun i => add_le_add (hw i) (hg i))

/-- Precisely the note's displayed maximum bound, with its finite
nonempty maximum, in addition to the product-distance corollary. -/
def maxEndpointError (k : ℕ) (hk : 0 < k) (w g w' g' : Fin k → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin k)).sup'
    ⟨⟨0,hk⟩, Finset.mem_univ _⟩ (fun i => |w i-w' i|+|g i-g' i|)

theorem cloud_hausdorff_max_le (k : ℕ) (hk : 0 < k) (w g w' g' : Fin k → ℝ) :
    hausdorffDist (cloud k w g : Set ℝ) (cloud k w' g' : Set ℝ) ≤
      eps k*maxEndpointError k hk w g w' g' := by
  have hbound (i : Fin k) : |w i-w' i|+|g i-g' i| ≤ maxEndpointError k hk w g w' g' := by
    unfold maxEndpointError
    exact Finset.le_sup' (fun j : Fin k => |w j-w' j|+|g j-g' j|) (Finset.mem_univ i)
  apply cloud_hausdorff_le_of_bound
  · exact (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hbound ⟨0,hk⟩)
  · exact hbound

/-- Form the bounded-budget finite-subset configuration. -/
def config (k r : ℕ) (hk : 0 < k) (w g : Fin k → ℝ) (h : Admissible k w g)
    (hc : (Finset.univ.filter (fun i => 0 < g i)).card ≤ r) :
    IntervalSubsets (k+r) :=
  ⟨cloud k w g,cloud_nonempty k hk w g,by rw [cloud_card k h]; omega, cloud_subset k h⟩

#print axioms cloud_card
#print axioms cloud_parameters
#print axioms cloud_hausdorff_le
#print axioms cloud_hausdorff_max_le
end
end IllanesObstruction


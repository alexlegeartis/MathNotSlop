import Sphere
import Clusters
import Mathlib.Tactic.FieldSimp

open BigOperators Metric Set
namespace IllanesObstruction
noncomputable section

/-- All parameters of the note's finite cluster construction on the actual
Euclidean unit sphere. The split budget r is global. -/
theorem sphere_admissible (k r : ℕ) (x : SphereN (k+2*r)) :
    Admissible k (wCoord k r x.1) (paddedSplit k r (zCoord k r x.1)) :=
  ⟨wCoord_bound k r x,fun i => ⟨padded_nonneg k r _ i,
    padded_bound k r _ (zCoord_bound k r x) i⟩⟩

def A (k r : ℕ) (hk : 2*r+1 ≤ k) (x : SphereN (k+2*r)) :
    IntervalSubsets (k+r) :=
  config k r (by omega) (wCoord k r x.1) (paddedSplit k r (zCoord k r x.1))
    (sphere_admissible k r x) (padded_card k r hk _)

theorem A_dist_bound (k r : ℕ) (hk : 2*r+1 ≤ k) (x y : SphereN (k+2*r)) :
    dist (A k r hk x) (A k r hk y) ≤ eps k*(
      dist (wCoord k r x.1) (wCoord k r y.1) +
      dist (paddedSplit k r (zCoord k r x.1)) (paddedSplit k r (zCoord k r y.1))) := by
  rw [FiniteSubsets.dist_eq]
  exact cloud_hausdorff_le k _ _ _ _

theorem A_exact_max_bound (k r : ℕ) (hk : 2*r+1 ≤ k) (x y : SphereN (k+2*r)) :
    dist (A k r hk x) (A k r hk y) ≤ eps k * maxEndpointError k (by omega)
      (wCoord k r x.1) (paddedSplit k r (zCoord k r x.1))
      (wCoord k r y.1) (paddedSplit k r (zCoord k r y.1)) := by
  rw [FiniteSubsets.dist_eq]
  exact cloud_hausdorff_max_le k (by omega) _ _ _ _

theorem A_continuous (k r : ℕ) (hk : 2*r+1 ≤ k) :
    Continuous (A k r hk) := by
  have hw : Continuous (fun x : SphereN (k+2*r) => wCoord k r x.1) :=
    (wCoord_continuous k r).comp continuous_subtype_val
  have hg : Continuous (fun x : SphereN (k+2*r) => paddedSplit k r (zCoord k r x.1)) :=
    (padded_continuous k r).comp ((zCoord_continuous k r).comp continuous_subtype_val)
  rw [Metric.continuous_iff]
  intro x ε hε
  have hp := eps_pos k
  have he : 0 < ε/(2*eps k) := div_pos hε (by positivity)
  obtain ⟨δw,hδw,hw⟩ := Metric.continuous_iff.mp hw x _ he
  obtain ⟨δg,hδg,hg⟩ := Metric.continuous_iff.mp hg x _ he
  refine ⟨min δw δg,lt_min hδw hδg,?_⟩
  intro y hy
  have h1 := hw y (hy.trans_le (min_le_left _ _))
  have h2 := hg y (hy.trans_le (min_le_right _ _))
  calc
    _ ≤ _ := A_dist_bound k r hk y x
    _ < eps k*(ε/(2*eps k)+ε/(2*eps k)) :=
      mul_lt_mul_of_pos_left (add_lt_add h1 h2) hp
    _ = ε := by
      field_simp [hp.ne']
      ring

/-- Matching antipodal clouds would recover both independent centers
and half-diameters cluster by cluster, contradicting the unit norm. -/
theorem A_separates (k r : ℕ) (hk : 2*r+1 ≤ k) (x : SphereN (k+2*r)) :
    A k r hk x ≠ A k r hk (antipode x) := by
  intro heq
  have he : cloud k (wCoord k r x.1) (paddedSplit k r (zCoord k r x.1)) =
      cloud k (wCoord k r (antipode x).1) (paddedSplit k r (zCoord k r (antipode x).1)) :=
    congrArg FiniteSubsets.carrier heq
  have hp := cloud_parameters k (sphere_admissible k r x) (sphere_admissible k r (antipode x)) he
  have hw : wCoord k r x.1 = -wCoord k r x.1 := by
    simpa [antipode,wCoord_neg] using hp.1
  have hw0 : wCoord k r x.1 = 0 := by
    funext i
    have hh := congrFun hw i
    change wCoord k r x.1 i = -wCoord k r x.1 i at hh
    change wCoord k r x.1 i = 0
    linarith
  have hg : paddedSplit k r (zCoord k r x.1) = paddedSplit k r (-zCoord k r x.1) := by
    simpa [antipode,zCoord_neg] using hp.2
  have hz0 := padded_equal_neg_zero k r hk _ (zCoord_sum_zero k r x.1) hg
  exact sphere_nonzero x (coords_zero k r x.1 hw0 hz0)

/-- The literal continuous linear coordinate inclusion R^d→R^D. -/
def pad (d D : ℕ) (x : Fin d → ℝ) (i : Fin D) : ℝ :=
  if h : i.val < d then x ⟨i.val,h⟩ else 0

theorem pad_continuous (d D : ℕ) : Continuous (pad d D) := by
  apply continuous_pi
  intro i
  unfold pad
  split
  · exact continuous_apply _
  · exact continuous_const

theorem pad_injective {d D : ℕ} (h : d ≤ D) : Function.Injective (pad d D) := by
  intro x y he
  funext i
  have hh := congrFun he (Fin.castLE h i)
  simpa [pad,i.isLt] using hh

/-- Core obstruction: every continuous injection into R^d needs at least
k+2r coordinates. The only external input is the stated, established
Borsuk–Ulam theorem, applied to the actual Euclidean sphere and continuous
coordinate inclusion. -/
theorem cluster_dimension_lower (bu : BorsukUlam) {n k r d : ℕ}
    (hn : k+r=n) (hk : 2*r+1 ≤ k)
    (f : IntervalSubsets n → Fin d → ℝ) (hf : Continuous f) (hinj : Function.Injective f) :
    k+2*r ≤ d := by
  subst n
  by_contra h
  have hd : d ≤ k+2*r-1 := by omega
  let F : SphereN (k+2*r) → Fin (k+2*r-1) → ℝ :=
    pad d (k+2*r-1) ∘ f ∘ A k r hk
  have hF : Continuous F :=
    (pad_continuous d _).comp (hf.comp (A_continuous k r hk))
  obtain ⟨x,hx⟩ := borsukUlam_all bu (k+2*r) (by omega) F hF
  exact A_separates k r hk x (hinj (pad_injective hd hx))

def splitBudget (n : ℕ) : ℕ := (n-1)/3
def numCenters (n : ℕ) : ℕ := n-splitBudget n

theorem budgets (n : ℕ) (hn : 1 ≤ n) :
    numCenters n+splitBudget n=n ∧
    2*splitBudget n+1≤numCenters n ∧
    numCenters n+2*splitBudget n=n+splitBudget n := by
  unfold numCenters splitBudget
  omega

/-- For every positive integer n, all continuous injections of the
actual Hausdorff finite-subset space into R^d satisfy the note's bound. -/
theorem interval_embedding_lower (bu : BorsukUlam) {n d : ℕ} (hn : 1≤n)
    (f : IntervalSubsets n → Fin d → ℝ) (hf : Continuous f) (hinj : Function.Injective f) :
    n+(n-1)/3 ≤ d := by
  rcases budgets n hn with ⟨h1,h2,h3⟩
  have h := cluster_dimension_lower bu h1 h2 f hf hinj
  rw [h3] at h
  exact h

theorem line_embedding_lower (bu : BorsukUlam) {n d : ℕ} (hn : 1≤n)
    (f : LineSubsets n → Fin d → ℝ) (hf : Continuous f) (hinj : Function.Injective f) :
    n+(n-1)/3 ≤ d := by
  let j : IntervalSubsets n → LineSubsets n :=
    FiniteSubsets.inclusion (Set.subset_univ _)
  have hc : Continuous j := FiniteSubsets.include_continuous _
  have hi : Function.Injective j := FiniteSubsets.include_injective _
  exact interval_embedding_lower bu hn (f ∘ j) (hf.comp hc) (hinj.comp hi)

theorem interval_no_embedding_nplus1 (bu : BorsukUlam) {n : ℕ} (hn : 7≤n) :
    ¬ ∃ f : IntervalSubsets n → Fin (n+1) → ℝ, Continuous f ∧ Function.Injective f := by
  rintro ⟨f,hf,hi⟩
  have hh := interval_embedding_lower bu (by omega : 1≤n) f hf hi
  omega

theorem line_no_embedding_nplus1 (bu : BorsukUlam) {n : ℕ} (hn : 7≤n) :
    ¬ ∃ f : LineSubsets n → Fin (n+1) → ℝ, Continuous f ∧ Function.Injective f := by
  rintro ⟨f,hf,hi⟩
  have hh := line_embedding_lower bu (by omega : 1≤n) f hf hi
  omega

def Embeds (n d : ℕ) : Prop :=
  ∃ f : IntervalSubsets n → Fin d → ℝ, Topology.IsEmbedding f

/-- Illanes's exact universal yes/no question. We do not classify n=5,6. -/
theorem illanes_question13_1_negative (bu : BorsukUlam) :
    ¬∀ n : ℕ, 5≤n → Embeds n (n+1) := by
  intro h
  obtain ⟨f,hf⟩ := h 7 (by omega)
  exact interval_no_embedding_nplus1 bu (by omega : 7≤7)
    ⟨f,hf.continuous,hf.injective⟩

/-- The established Kovalev existence theorem used by the note only
to guarantee a least embedding dimension; it is recorded as a precise
external theorem hypothesis, not a custom axiom. Source:
Kovalev, Proc. AMS 143 (2015), 801–809, DOI 10.1090/S0002-9939-2014-12280-5.
The paper proves a stronger bi-Lipschitz embedding of F_n(ℝ). -/
def KovalevLineEmbedding : Prop :=
  ∀ n : ℕ, 1≤n → ∃ d : ℕ, ∃ f : LineSubsets n → Fin d → ℝ, Topology.IsEmbedding f

theorem interval_embeds_of_Kovalev (kov : KovalevLineEmbedding) (n : ℕ) (hn : 1≤n) :
    ∃ d, Embeds n d := by
  obtain ⟨d,f,hf⟩ := kov n hn
  let j : IntervalSubsets n → LineSubsets n := FiniteSubsets.inclusion (Set.subset_univ _)
  have hj : Isometry j := FiniteSubsets.include_isometry _
  exact ⟨d,f∘j,hf.comp hj.isEmbedding⟩

/-- The least Euclidean embedding dimension, defined when existence is
known (e.g. by the external theorem above). -/
def embeddingDimension (n : ℕ) (hex : ∃ d, Embeds n d) : ℕ := by
  classical
  exact Nat.find hex

theorem embeddingDimension_lower (bu : BorsukUlam) (n : ℕ) (hn : 1≤n)
    (hex : ∃ d, Embeds n d) :
    n+(n-1)/3 ≤ embeddingDimension n hex := by
  classical
  obtain ⟨f,hf⟩ := Nat.find_spec hex
  exact interval_embedding_lower bu hn f hf.continuous hf.injective

theorem embeddingDimension_lower_from_Kovalev (bu : BorsukUlam)
    (kov : KovalevLineEmbedding) (n : ℕ) (hn : 1≤n) :
    n+(n-1)/3 ≤ embeddingDimension n (interval_embeds_of_Kovalev kov n hn) :=
  embeddingDimension_lower bu n hn (interval_embeds_of_Kovalev kov n hn)

#check BorsukUlam
#check KovalevLineEmbedding
#check A_continuous
#check A_separates
#check interval_embedding_lower
#check line_embedding_lower
#check illanes_question13_1_negative
#check embeddingDimension_lower_from_Kovalev
#print axioms A_exact_max_bound
#print axioms A_continuous
#print axioms A_separates
#print axioms interval_embedding_lower
#print axioms line_embedding_lower
#print axioms interval_no_embedding_nplus1
#print axioms line_no_embedding_nplus1
#print axioms illanes_question13_1_negative
#print axioms embeddingDimension_lower
#print axioms embeddingDimension_lower_from_Kovalev
end
end IllanesObstruction


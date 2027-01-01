import Median
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

open BigOperators
namespace IllanesObstruction
noncomputable section

/-- The actual Euclidean unit sphere in R^D, with the finite-product
topology. Its definition does not use a different sphere norm. -/
abbrev SphereN (D : ℕ) := {x : Fin D → ℝ // (∑ i, (x i)^2) = 1}

def antipode {D : ℕ} (x : SphereN D) : SphereN D :=
  ⟨-x.1,by simpa [Pi.neg_apply] using x.2⟩

theorem sphere_coordinate_bound {D : ℕ} (x : SphereN D) (i : Fin D) :
    |x.1 i| ≤ 1 := by
  have hh : (x.1 i)^2 ≤ ∑ j, (x.1 j)^2 :=
    Finset.single_le_sum (f := fun j : Fin D => (x.1 j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ _)
  rw [x.2] at hh
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem sphere_nonzero {D : ℕ} (x : SphereN D) : x.1 ≠ 0 := by
  intro h
  have he := x.2
  rw [h] at he
  simp at he

/-- Independent k centers, plus 2r free coordinates for the split
vector. The last split coordinate is chosen to make the sum zero.
Scaling the latter by 2r+1 bounds every coordinate by 1. This is an
explicit odd linear injective parameterization of the desired
zero-sum hyperplane; the sphere domain is unchanged. -/
def wCoord (k r : ℕ) (x : Fin (k+2*r) → ℝ) (i : Fin k) : ℝ :=
  x (Fin.castAdd (2*r) i)

def tailCoord (k r : ℕ) (x : Fin (k+2*r) → ℝ) (i : Fin (2*r)) : ℝ :=
  x (Fin.natAdd k i) / (2*(r:ℝ)+1)

def zCoord (k r : ℕ) (x : Fin (k+2*r) → ℝ) : Fin (2*r+1) → ℝ :=
  Fin.snoc (tailCoord k r x) (-∑ j, tailCoord k r x j)

theorem tail_denom_pos (r : ℕ) : 0 < (2*(r:ℝ)+1) := by positivity

theorem wCoord_continuous (k r : ℕ) : Continuous (wCoord k r) := by
  apply continuous_pi
  intro i
  exact continuous_apply _

theorem tailCoord_continuous (k r : ℕ) (i : Fin (2*r)) :
    Continuous (fun x => tailCoord k r x i) :=
  (continuous_apply _).div_const _

theorem zCoord_continuous (k r : ℕ) : Continuous (zCoord k r) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [zCoord,Fin.snoc_last]
    exact (continuous_finsetSum _ (fun j _ => tailCoord_continuous k r j)).neg
  · simp only [zCoord,Fin.snoc_castSucc]
    exact tailCoord_continuous k r j

theorem wCoord_neg (k r : ℕ) (x : Fin (k+2*r) → ℝ) :
    wCoord k r (-x) = -wCoord k r x := rfl
theorem tailCoord_neg (k r : ℕ) (x : Fin (k+2*r) → ℝ) (i : Fin (2*r)) :
    tailCoord k r (-x) i = -tailCoord k r x i := by
  simp [tailCoord,neg_div]
theorem zCoord_neg (k r : ℕ) (x : Fin (k+2*r) → ℝ) :
    zCoord k r (-x) = -zCoord k r x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [zCoord,tailCoord_neg,Finset.sum_neg_distrib]
  · simp [zCoord,tailCoord_neg]

theorem zCoord_sum_zero (k r : ℕ) (x : Fin (k+2*r) → ℝ) :
    ∑ i, zCoord k r x i = 0 := by simp [zCoord,Fin.sum_univ_castSucc]

theorem wCoord_bound (k r : ℕ) (x : SphereN (k+2*r)) (i : Fin k) :
    |wCoord k r x.1 i| ≤ 1 := sphere_coordinate_bound x _

theorem tailCoord_bound (k r : ℕ) (x : SphereN (k+2*r)) (i : Fin (2*r)) :
    |tailCoord k r x.1 i| ≤ 1/(2*(r:ℝ)+1) := by
  unfold tailCoord
  rw [abs_div, abs_of_pos (tail_denom_pos r)]
  exact div_le_div_of_nonneg_right (sphere_coordinate_bound x _) (tail_denom_pos r).le

theorem zCoord_bound (k r : ℕ) (x : SphereN (k+2*r)) (i : Fin (2*r+1)) :
    |zCoord k r x.1 i| ≤ 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [zCoord,Fin.snoc_last,abs_neg]
    calc
      _ ≤ ∑ j, |tailCoord k r x.1 j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (2*r), 1/(2*(r:ℝ)+1) :=
        Finset.sum_le_sum (fun j _ => tailCoord_bound k r x j)
      _ ≤ 1 := by
        simp [Finset.sum_const,nsmul_eq_mul,Nat.cast_mul]
        apply (div_le_iff₀ (tail_denom_pos r)).mpr
        linarith
  · simp only [zCoord,Fin.snoc_castSucc]
    exact (tailCoord_bound k r x j).trans (by
      apply (div_le_iff₀ (tail_denom_pos r)).mpr
      nlinarith [show 0 ≤ (r:ℝ) by positivity])

theorem coords_zero (k r : ℕ) (x : Fin (k+2*r) → ℝ)
    (hw : wCoord k r x = 0) (hz : zCoord k r x = 0) : x = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hh := congrFun hw j
    exact hh
  · have hh := congrFun hz j.castSucc
    simp [zCoord,tailCoord] at hh
    exact hh.resolve_right (tail_denom_pos r).ne'

/-- Zero-padding to the number k of independent clusters, using
the first 2r+1 coordinates and no new split coordinates. -/
def paddedSplit (k r : ℕ) (z : Fin (2*r+1) → ℝ) (i : Fin k) : ℝ :=
  if h : i.val < 2*r+1 then splitSize r z ⟨i.val,h⟩ else 0

theorem padded_at_cast (k r : ℕ) (hk : 2*r+1 ≤ k)
    (z : Fin (2*r+1) → ℝ) (i : Fin (2*r+1)) :
    paddedSplit k r z (Fin.castLE hk i) = splitSize r z i := by
  simp [paddedSplit,i.isLt]

theorem padded_nonneg (k r : ℕ) (z : Fin (2*r+1) → ℝ) (i : Fin k) :
    0 ≤ paddedSplit k r z i := by
  unfold paddedSplit
  split
  · exact splitSize_nonneg _ _ _
  · exact le_rfl

theorem padded_bound (k r : ℕ) (z : Fin (2*r+1) → ℝ)
    (hz : ∀ i, |z i|≤1) (i : Fin k) : paddedSplit k r z i ≤ 2 := by
  unfold paddedSplit
  split
  · exact splitSize_bound _ _ _ hz
  · norm_num

theorem padded_antipodal_disjoint (k r : ℕ) (z : Fin (2*r+1) → ℝ)
    (i : Fin k) : ¬ (0 < paddedSplit k r z i ∧ 0 < paddedSplit k r (-z) i) := by
  unfold paddedSplit
  split
  · rename_i h
    exact splitSize_antipodal_disjoint r z ⟨i.val,h⟩
  · simp

theorem padded_card (k r : ℕ) (hk : 2*r+1 ≤ k) (z : Fin (2*r+1) → ℝ) :
    (Finset.univ.filter (fun i : Fin k => 0 < paddedSplit k r z i)).card ≤ r := by
  classical
  have hsub : (Finset.univ.filter (fun i : Fin k => 0 < paddedSplit k r z i)) ⊆
      (Finset.univ.filter (fun i : Fin (2*r+1) => 0 < splitSize r z i)).image (Fin.castLE hk) := by
    intro i hi
    have hp := (Finset.mem_filter.mp hi).2
    unfold paddedSplit at hp
    split at hp
    · rename_i h
      exact Finset.mem_image.mpr ⟨⟨i.val,h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,by rfl⟩
    · exact (lt_irrefl _ hp).elim
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (splitSize_card r z))

theorem padded_continuous (k r : ℕ) :
    Continuous (paddedSplit k r) := by
  apply continuous_pi
  intro i
  unfold paddedSplit
  split
  · exact splitSize_continuous _ _
  · exact continuous_const

theorem padded_equal_neg_zero (k r : ℕ) (hk : 2*r+1 ≤ k)
    (z : Fin (2*r+1) → ℝ) (hs : ∑ i, z i = 0)
    (h : paddedSplit k r z = paddedSplit k r (-z)) : z=0 := by
  apply splitSize_equal_neg_zero r z hs
  intro i
  rw [← padded_at_cast k r hk z i, ← padded_at_cast k r hk (-z) i,h]

/-- The precise standard Borsuk–Ulam theorem, left as a typed external
known theorem, not an axiom declaration: for Euclidean sphere dimension at least one (D≥2), a continuous
map from the Euclidean unit sphere S^(D−1) into R^(D−1) has an antipodal
coincidence. Borsuk (1933), DOI 10.4064/fm-20-1-177-190. -/
def BorsukUlam : Prop :=
  ∀ D : ℕ, 1 < D → ∀ f : SphereN D → (Fin (D-1) → ℝ), Continuous f →
    ∃ x : SphereN D, f x = f (antipode x)

/-- The zero-dimensional sphere case is proved directly, so the
external theorem need only cover the usual positive sphere dimensions. -/
theorem borsukUlam_all (bu : BorsukUlam) (D : ℕ) (hD : 0 < D)
    (f : SphereN D → Fin (D-1) → ℝ) (hf : Continuous f) :
    ∃ x : SphereN D, f x = f (antipode x) := by
  by_cases h : 1 < D
  · exact bu D h f hf
  · have h1 : D=1 := by omega
    subst D
    let x : SphereN 1 := ⟨fun _ => 1,by simp⟩
    refine ⟨x,?_⟩
    funext j
    exact Fin.elim0 j

#print axioms borsukUlam_all
#print axioms zCoord_sum_zero
#print axioms zCoord_bound
#print axioms coords_zero
#print axioms padded_antipodal_disjoint
#print axioms padded_card
end
end IllanesObstruction


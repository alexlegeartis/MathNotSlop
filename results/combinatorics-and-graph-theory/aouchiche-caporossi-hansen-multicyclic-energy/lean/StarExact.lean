import StarThreshold
import Mathlib.Tactic.NoncommRing

open Matrix BigOperators
namespace ACH
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Difference of two unit vectors: the center basis vector and the
normalized leaf vector. -/
def starDifference (center : ι) (L : Finset ι) : ι→ℝ :=
  fun i => (if i=center then 1 else 0)-(if i∈L then 1/Real.sqrt L.card else 0)

theorem starDifference_sq_norm (center : ι) (L : Finset ι)
    (hc : center∉L) (hL : L.Nonempty) :
    starDifference center L ⬝ᵥ starDifference center L=2 := by
  let t := Real.sqrt (L.card:ℝ)
  have htpos : 0<t := Real.sqrt_pos.2 (by exact_mod_cast Finset.card_pos.mpr hL)
  have htsq : t^2=(L.card:ℝ) := Real.sq_sqrt (by positivity)
  have hpt (i : ι) : (starDifference center L i)^2=
      (if i=center then (1:ℝ) else 0)+(if i∈L then (1/t)^2 else 0) := by
    by_cases h : i=center
    · subst i
      simp [starDifference,hc]
    · by_cases hi : i∈L <;> simp [starDifference,h,hi,t]
  rw [dot_self_eq_sq]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib]
  have hsum : (∑ i : ι, if i∈L then (1/t)^2 else 0)=(L.card:ℝ)*(1/t)^2 := by
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun i => i∈L)=L := by ext i; simp
    rw [he]
    simp
  rw [hsum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  field_simp
  nlinarith

/-- The Householder reflection swapping the center vector and the
normalized leaf vector. -/
def starSwap (center : ι) (L : Finset ι) : Matrix ι ι ℝ :=
  1-Matrix.vecMulVec (starDifference center L) (starDifference center L)

theorem starSwap_orthogonal (center : ι) (L : Finset ι)
    (hc : center∉L) (hL : L.Nonempty) : Orthogonal (starSwap center L) := by
  let w := starDifference center L
  let D := Matrix.vecMulVec w w
  have hw : w ⬝ᵥ w=2 := starDifference_sq_norm center L hc hL
  have hd : D*D=(2:ℝ) • D := by
    unfold D
    rw [Matrix.vecMulVec_mul_vecMulVec,hw]
    ext i j
    simp [Matrix.vecMulVec]
    ring
  have ht : (starSwap center L)ᵀ=starSwap center L := by
    simp [starSwap,Matrix.transpose_sub,Matrix.transpose_vecMulVec]
  have hs : starSwap center L*starSwap center L=1 := by
    change (1-D)*(1-D)=1
    calc
      _ = 1-D-D+D*D := by noncomm_ring
      _ = _ := by
        rw [hd]
        ext i j
        simp
        ring
  constructor <;> rw [ht,hs]

theorem starSwap_center_leaf (center : ι) (L : Finset ι)
    (hc : center∉L) (j : ι) (hj : j∈L) :
    starSwap center L center j=1/Real.sqrt L.card := by
  have hne : j≠center := fun h => hc (h ▸ hj)
  simp [starSwap,starDifference,Matrix.vecMulVec,Matrix.sub_apply,Matrix.one_apply,
    hc,hj,hne,Ne.symm hne]

theorem starSwap_leaf_center (center : ι) (L : Finset ι)
    (hc : center∉L) (j : ι) (hj : j∈L) :
    starSwap center L j center=1/Real.sqrt L.card := by
  have hne : j≠center := fun h => hc (h ▸ hj)
  simp [starSwap,starDifference,Matrix.vecMulVec,Matrix.sub_apply,Matrix.one_apply,
    hc,hj,hne,Ne.symm hne]

/-- Exact standard energy 2√s of a star of s leaves with any number
of ambient isolated vertices, including s=0. -/
theorem star_energy_exact (center : ι) (L : Finset ι) (hc : center∉L) :
    energy (starMatrix center L) (starMatrix_hermitian center L)=2*Real.sqrt L.card := by
  apply le_antisymm (star_energy_upper center L)
  by_cases hL : L.Nonempty
  · have hpos : 0<Real.sqrt (L.card:ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast Finset.card_pos.mpr hL)
    have hsq := Real.sq_sqrt (show (0:ℝ)≤L.card by positivity)
    have he : pair (starSwap center L) (starMatrix center L)=2*Real.sqrt L.card := by
      rw [star_pair_eq]
      have h1 : (∑ j∈L,starSwap center L center j)=∑ j∈L,1/Real.sqrt L.card :=
        Finset.sum_congr rfl (fun j hj => starSwap_center_leaf center L hc j hj)
      have h2 : (∑ j∈L,starSwap center L j center)=∑ j∈L,1/Real.sqrt L.card :=
        Finset.sum_congr rfl (fun j hj => starSwap_leaf_center center L hc j hj)
      rw [h1,h2]
      simp only [Finset.sum_const,nsmul_eq_mul]
      field_simp
      nlinarith
    exact he ▸ ortho_pair_le_energy (starMatrix center L) (starMatrix_hermitian center L)
      (starSwap center L) (starSwap_orthogonal center L hc hL)
  · have he : L=∅ := Finset.not_nonempty_iff_eq_empty.mp hL
    rw [he]
    simp only [Finset.card_empty,Nat.cast_zero,Real.sqrt_zero,mul_zero]
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

#print axioms starSwap_orthogonal
#print axioms star_energy_exact
end
end ACH

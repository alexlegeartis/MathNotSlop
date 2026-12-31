import CycleEnergy

open Matrix BigOperators
namespace ACH
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem orthogonal_row_sq {Q : Matrix ι ι ℝ} (hQ : Orthogonal Q) (i : ι) :
    ∑ j,Q i j^2=1 := orthogonal_column_sq (orthogonal_transpose hQ) i

/-- Cauchy-Schwarz for a subset of a vector with Euclidean norm one. -/
theorem subset_sum_le_sqrt_card (L : Finset ι) (f : ι→ℝ)
    (hf : ∑ i,f i^2=1) : (∑ i∈L,f i)≤Real.sqrt L.card := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq L f (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul] at h1
  have h2 : (∑ i∈L,f i^2)≤1 := by
    rw [← hf]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  have hc : (0:ℝ)≤L.card := Nat.cast_nonneg _
  have h3 := mul_le_mul_of_nonneg_right h2 hc
  have he : (∑ i∈L,f i)^2≤(L.card:ℝ) := by linarith
  exact Real.le_sqrt_of_sq_le he

/-- Star adjacency with the specified center and finite leaf set;
the application below always has center outside its leaves. -/
def starMatrix (center : ι) (L : Finset ι) : Matrix ι ι ℝ :=
  fun i j => (if i=center ∧ j∈L then 1 else 0)+
    (if j=center ∧ i∈L then 1 else 0)

theorem starMatrix_hermitian (center : ι) (L : Finset ι) :
    (starMatrix center L).IsHermitian := by
  apply hermitian_of_transpose
  ext i j
  simp [starMatrix,add_comm]

theorem star_row_part (Q : Matrix ι ι ℝ) (center : ι) (L : Finset ι) :
    (∑ i,∑ j,Q i j*(if i=center ∧ j∈L then 1 else 0))=∑ j∈L,Q center j := by
  rw [Finset.sum_eq_single center]
  · simp only [true_and,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
    have he : Finset.univ.filter (fun j => j∈L)=L := by ext j; simp
    rw [he]
  · intro j hj hne
    simp [hne]
  · simp

theorem star_pair_eq (Q : Matrix ι ι ℝ) (center : ι) (L : Finset ι) :
    pair Q (starMatrix center L)=(∑ j∈L,Q center j)+(∑ j∈L,Q j center) := by
  simp only [pair_eq_sum,starMatrix,mul_add,Finset.sum_add_distrib]
  rw [star_row_part]
  have hh : (∑ i,∑ j,Q i j*(if j=center ∧ i∈L then 1 else 0))=
      ∑ j∈L,Q j center := by
    rw [Finset.sum_comm]
    exact star_row_part Qᵀ center L
  rw [hh]

/-- Exact hub-star upper bound for any center and leaf set, with
isolated vertices present in the ambient matrix. The note uses the
exact equality 2√s for a star; here its needed upper bound follows
directly from the orthogonal trace test and Cauchy-Schwarz. -/
theorem star_energy_upper (center : ι) (L : Finset ι) :
    energy (starMatrix center L) (starMatrix_hermitian center L)≤2*Real.sqrt L.card := by
  obtain ⟨Q,hQ,hpair⟩ := energy_attained (starMatrix center L) (starMatrix_hermitian center L)
  rw [← hpair,star_pair_eq]
  have h1 := subset_sum_le_sqrt_card L (Q center) (orthogonal_row_sq hQ center)
  have h2 := subset_sum_le_sqrt_card L (fun i => Q i center) (orthogonal_column_sq hQ center)
  linarith

theorem gamma_gt : (9:ℝ)/50<gamma := by
  have hsq := Real.sq_sqrt (show (0:ℝ)≤73 by norm_num)
  have hn := Real.sqrt_nonneg (73:ℝ)
  have h : (427:ℝ)/50<Real.sqrt 73 := by
    by_contra! hh
    nlinarith
  unfold gamma
  linarith

theorem sqrt_sum_le_sqrt_twice (p q : ℕ) :
    Real.sqrt p+Real.sqrt q≤Real.sqrt (2*((p:ℝ)+q)) := by
  have hp := Real.sq_sqrt (show (0:ℝ)≤p by positivity)
  have hq := Real.sq_sqrt (show (0:ℝ)≤q by positivity)
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (Real.sqrt p-Real.sqrt q)]

/-- The strict linear minus square-root gap for the full claimed
r≥256 range (p=ceil(r/2), q=floor(r/2)). -/
theorem strict_gap (r : ℕ) (hr : 256≤r) :
    0<2*(r/2:ℕ)*gamma-
      2*(Real.sqrt ((r+1)/2:ℕ)+Real.sqrt (r/2:ℕ)) := by
  let p : ℕ := (r+1)/2
  let q : ℕ := r/2
  have hpq : p+q=r := by unfold p q; omega
  have hq : 0<q := by unfold q; omega
  have hq2 : r≤2*q+1 := by unfold q; omega
  have hq2R : (r:ℝ)≤2*(q:ℝ)+1 := by exact_mod_cast hq2
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hrR : (256:ℝ)≤r := by exact_mod_cast hr
  have hnon : (0:ℝ)≤r := by positivity
  have hquad : (2*Real.sqrt (2*(r:ℝ)))^2<((9:ℝ)/50*((r:ℝ)-1))^2 := by
    have hs := Real.sq_sqrt (show (0:ℝ)≤2*(r:ℝ) by positivity)
    have hmul := mul_nonneg (sub_nonneg.mpr hrR) hnon
    nlinarith
  have hright : (0:ℝ)≤(9:ℝ)/50*((r:ℝ)-1) := by nlinarith
  have hstrict : 2*Real.sqrt (2*(r:ℝ))<(9:ℝ)/50*((r:ℝ)-1) := by
    have hn := Real.sqrt_nonneg (2*(r:ℝ))
    nlinarith
  have hsum := sqrt_sum_le_sqrt_twice p q
  have hcast : (p:ℝ)+(q:ℝ)=(r:ℝ) := by exact_mod_cast hpq
  rw [hcast] at hsum
  have hlinear : (9:ℝ)/50*((r:ℝ)-1)<2*(q:ℝ)*gamma := by
    have hh := mul_lt_mul_of_pos_left gamma_gt (show 0<2*(q:ℝ) by positivity)
    linarith
  change 0<2*(q:ℝ)*gamma-2*(Real.sqrt p+Real.sqrt q)
  linarith

#print axioms star_energy_upper
#print axioms strict_gap
end
end ACH

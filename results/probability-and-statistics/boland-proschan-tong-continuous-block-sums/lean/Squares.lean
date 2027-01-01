import Heat
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace BlockSums

def hinge (z t : ℝ) : ℝ := max (z-t) 0

theorem hinge_majorization {n : ℕ} (x y : V n) (h : Majorizes x y) (t : ℝ) :
    (∑ i,hinge (y i) t) ≤ ∑ i,hinge (x i) t := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun i=>t<y i)
  have he : (∑ i,hinge (y i) t)=∑ i ∈ s,(y i-t) := by
    unfold s
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : t<y i
    · simp [hinge,h,max_eq_left (sub_nonneg.mpr h.le)]
    · simp [hinge,h,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  obtain ⟨r,hr,hs⟩ := h.2 s
  rw [he,Finset.sum_sub_distrib,Finset.sum_const, nsmul_eq_mul]
  calc
    (∑ i ∈ s,y i) - (s.card:ℝ)*t ≤ (∑ i ∈ r,x i)-(r.card:ℝ)*t := by
      rw [hr]; linarith
    _ = ∑ i ∈ r,(x i-t) := by rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ r,hinge (x i) t := Finset.sum_le_sum fun i _=>le_max_left _ _
    _ ≤ ∑ i,hinge (x i) t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>le_max_right _ _)

theorem hinge_cont (z : ℝ) : Continuous (hinge z) := by unfold hinge; fun_prop

theorem hinge_integral {L U z : ℝ} (hL : L≤z) (hU : z≤U) :
    (∫ t in L..U,hinge z t)=(z-L)^2/2 := by
  have H := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hinge_cont z |>.intervalIntegrable L z)
    (hinge_cont z |>.intervalIntegrable z U)
  rw [← H]
  have H1 : (∫ t in L..z,hinge z t)=∫ t in L..z,z-t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hL] at ht
    exact max_eq_left (sub_nonneg.mpr ht.2)
  have H2 : (∫ t in z..U,hinge z t)=∫ _ in z..U,(0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hU] at ht
    exact max_eq_right (sub_nonpos.mpr ht.1)
  rw [H1,H2,intervalIntegral.integral_zero,add_zero,
    intervalIntegral.integral_sub (f:=fun _ : ℝ=>z) (g:=fun t : ℝ=>t) (continuous_const.intervalIntegrable L z)
      (continuous_id.intervalIntegrable L z),intervalIntegral.integral_const,integral_id]
  simp [smul_eq_mul]
  ring

theorem sqsum_shift {n : ℕ} (x : V n) (L : ℝ) :
    (∑ i,(x i-L)^2) = sqsum x - 2*L*(∑ i,x i) + (n:ℝ)*L^2 := by
  calc
    (∑ i,(x i-L)^2) = ∑ i,(x i^2 - 2*L*x i + L^2) := by
      exact Finset.sum_congr rfl fun i _=>by ring
    _ = _ := by
      simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,sqsum]

/-- Self-contained square majorization via integrated positive parts.
This also checks the applicability of the classical convex-sum theorem. -/
theorem square_majorization : SquareMajorization := by
  intro n x y h
  let U : ℝ := (∑ i, |x i|)+(∑ i, |y i|)
  let L : ℝ := -U
  have hx : ∀ i,L≤x i ∧ x i≤U := by
    intro i
    have H : |x i|≤∑ j,|x j| := Finset.single_le_sum (fun j _=>abs_nonneg (x j)) (Finset.mem_univ i)
    have H' : 0≤∑ j,|y j| := Finset.sum_nonneg fun j _=>abs_nonneg (y j)
    exact abs_le.mp (show |x i|≤U by dsimp [U]; linarith)
  have hy : ∀ i,L≤y i ∧ y i≤U := by
    intro i
    have H : |y i|≤∑ j,|y j| := Finset.single_le_sum (fun j _=>abs_nonneg (y j)) (Finset.mem_univ i)
    have H' : 0≤∑ j,|x j| := Finset.sum_nonneg fun j _=>abs_nonneg (x j)
    exact abs_le.mp (show |y i|≤U by dsimp [U]; linarith)
  have hLU : L≤U := by
    dsimp [L,U]
    have hx' : 0≤∑ j,|x j| := Finset.sum_nonneg fun j _=>abs_nonneg (x j)
    have hy' : 0≤∑ j,|y j| := Finset.sum_nonneg fun j _=>abs_nonneg (y j)
    linarith
  have H := intervalIntegral.integral_mono_on (μ:=volume) hLU
    ((continuous_finsetSum _ (fun i _=>hinge_cont (y i))).intervalIntegrable _ _)
    ((continuous_finsetSum _ (fun i _=>hinge_cont (x i))).intervalIntegrable _ _)
    (fun t _=>hinge_majorization x y h t)
  rw [intervalIntegral.integral_finsetSum (fun i _=>(hinge_cont (y i)).intervalIntegrable _ _),
      intervalIntegral.integral_finsetSum (fun i _=>(hinge_cont (x i)).intervalIntegrable _ _)] at H
  simp_rw [hinge_integral (hy _).1 (hy _).2] at H -- explicit sums below if necessary
  simp_rw [hinge_integral (hx _).1 (hx _).2] at H
  rw [← Finset.sum_div,← Finset.sum_div,sqsum_shift,sqsum_shift] at H
  rw [h.1] at H
  linarith

end BlockSums

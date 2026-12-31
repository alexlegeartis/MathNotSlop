import Base
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
/-- Arbitrary pairwise lower distances can be attained by ordered real centers. -/
def centers (D : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => centers D n + 1 + ∑ j ∈ Finset.range (n+1), (D j (n+1) + D (n+1) j)
theorem centers_mono (D : ℕ → ℕ → ℝ) (hD : ∀ i j, 0 ≤ D i j) :
    Monotone (centers D) :=
  monotone_nat_of_le_succ (fun n => by
    rw [centers]
    have h : 0 ≤ ∑ j ∈ Finset.range (n+1), (D j (n+1) + D (n+1) j) :=
      Finset.sum_nonneg fun j _ => add_nonneg (hD ..) (hD ..)
    linarith)
theorem centers_lt_dist (D : ℕ → ℕ → ℝ) (hD : ∀ i j, 0 ≤ D i j)
    {i j : ℕ} (h : i < j) : D i j ≤ centers D j - centers D i ∧
                           D j i ≤ centers D j - centers D i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hik : i ≤ k := by omega
  have hm := centers_mono D hD hik
  have hf : i ∈ Finset.range (k+1) := Finset.mem_range.mpr h
  have hs : D i (k+1) + D (k+1) i ≤
      ∑ l ∈ Finset.range (k+1), (D l (k+1) + D (k+1) l) :=
    Finset.single_le_sum (f := fun l => D l (k+1)+D (k+1) l)
      (fun l _ => add_nonneg (hD ..) (hD ..)) hf
  rw [centers]
  constructor <;> linarith [hD i (k+1), hD (k+1) i]
theorem centers_dist (D : ℕ → ℕ → ℝ) (hD : ∀ i j, 0 ≤ D i j)
    {i j : ℕ} (h : i ≠ j) : D i j ≤ |centers D i - centers D j| := by
  rcases lt_or_gt_of_ne h with h' | h'
  · have hh := (centers_lt_dist D hD h').1
    calc
      _ ≤ centers D j-centers D i := hh
      _ = -(centers D i-centers D j) := by ring
      _ ≤ _ := neg_le_abs _
  · exact (centers_lt_dist D hD h').2.trans (le_abs_self _)
def K (β : ℝ) : ℝ := Real.exp (-1) / Real.sqrt (1+4*β)
def target (β : ℝ) (j : ℕ) : ℝ := A j * Real.exp (-β * w j ^ 2)
def weight (k : ℕ) : ℝ := (1/2 : ℝ)^(k+1)
def epsilon (β : ℝ) (j k : ℕ) : ℝ := (K β/4)*weight k*target β j
theorem K_pos {β : ℝ} (hβ : 0 < β) : 0 < K β := by unfold K; positivity
theorem target_pos (β : ℝ) (j : ℕ) : 0 < target β j := by unfold target; positivity [A_pos j]
theorem epsilon_pos {β : ℝ} (hβ : 0 < β) (j k : ℕ) : 0 < epsilon β j k := by
  unfold epsilon weight
  positivity [K_pos hβ, target_pos β j]
theorem weight_sum : Summable weight := by
  unfold weight; simp_rw [pow_succ]
  exact (summable_geometric_of_norm_lt_one (x := (1/2 : ℝ)) (by norm_num)).mul_right _
theorem weight_tsum : ∑' k, weight k = 1 := by
  unfold weight
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_norm_lt_one (ξ := (1/2 : ℝ)) (by norm_num)]
  norm_num
/-- Select a sufficient separation from a log-free elementary bound exp d ≥ d. -/
def D (β b : ℝ) (j k : ℕ) : ℝ :=
  R β b j + R β b k + Real.sqrt ((R β b k ^ 2 + 4*β) * (1 + A k / epsilon β j k))
theorem D_nonneg {β b : ℝ} (hβ : 0 < β) (j k : ℕ) : 0 ≤ D β b j k := by
  unfold D; positivity [R_pos β b j, R_pos β b k]
def c (β b : ℝ) := centers (D β b)
theorem interference_gauss {β b : ℝ} (hβ : 0 < β) {j k : ℕ} (hjk : j ≠ k)
    {x : ℝ} (hx : |x - c β b j| ≤ R β b j) :
    A k * Real.exp (-(x - c β b k)^2/(R β b k ^ 2 + 4*β)) ≤ epsilon β j k := by
  have hdist := centers_dist (D β b) (D_nonneg hβ) hjk
  change D β b j k ≤ |c β b j - c β b k| at hdist
  have htri : |c β b j - c β b k| ≤ |x-c β b j| + |x-c β b k| := by
    calc
      _ = |(c β b j-x)+(x-c β b k)| := by congr 1; ring
      _ ≤ _ := by rw [abs_sub_comm x (c β b j)]; exact abs_add_le _ _
  have hsqrt : Real.sqrt ((R β b k ^ 2 + 4*β)*(1+A k/epsilon β j k)) ≤ |x-c β b k| := by
    unfold D at hdist; linarith [R_pos β b k]
  have hden : 0 < R β b k ^ 2+4*β := by positivity
  have hε := epsilon_pos hβ j k
  have harg : 0 ≤ (R β b k ^ 2+4*β)*(1+A k/epsilon β j k) := by positivity [A_pos k]
  have hsq := sq_le_sq' (show -|x-c β b k| ≤ Real.sqrt _ by linarith [Real.sqrt_nonneg ((R β b k ^ 2+4*β)*(1+A k/epsilon β j k)), abs_nonneg (x-c β b k)]) hsqrt
  rw [Real.sq_sqrt harg, sq_abs] at hsq
  have hratio : A k/epsilon β j k ≤ (x-c β b k)^2/(R β b k ^ 2+4*β) := by
    apply (le_div_iff₀ hden).2
    nlinarith only [hsq, hden]
  let z := (x-c β b k)^2/(R β b k ^ 2+4*β)
  have hz : A k/epsilon β j k ≤ Real.exp z :=
    hratio.trans (le_of_lt (by linarith [Real.add_one_le_exp z]))
  have hmain : A k ≤ epsilon β j k * Real.exp z := by
    simpa [mul_comm] using (div_le_iff₀ hε).1 hz
  rw [neg_div]
  change A k * Real.exp (-z) ≤ epsilon β j k
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).2 hmain
end
end BCI

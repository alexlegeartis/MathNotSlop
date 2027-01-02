import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open Set Filter Topology
namespace AV

def n (j : ℕ) : ℝ := (j:ℝ)+1
def θ (j : ℕ) : ℝ := (1/2)^(j+1)
def D (j : ℕ) : ℝ := θ j / 16
def δ (j : ℕ) : ℝ := Real.exp (-(n j)^2-10)
def ε (j : ℕ) : ℝ := δ j * Real.exp (- n j)
def E (j : ℕ) : Set ℝ := Ioo (θ j-D j) (θ j+D j)
def J (j : ℕ) : Set ℝ := Ioo (θ j-δ j) (θ j+δ j)

theorem n_pos (j : ℕ) : 0<n j := by unfold n; positivity
theorem θ_pos (j : ℕ) : 0<θ j := by unfold θ; positivity
theorem θ_le (j : ℕ) : θ j≤1/2 := by
  unfold θ; rw [pow_succ]
  have h : (1/2:ℝ)^j≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith
theorem D_pos (j : ℕ) : 0<D j := div_pos (θ_pos j) (by norm_num)
theorem δ_pos (j : ℕ) : 0<δ j := Real.exp_pos _
theorem ε_pos (j : ℕ) : 0<ε j := mul_pos (δ_pos j) (Real.exp_pos _)
theorem ε_lt_δ (j : ℕ) : ε j<δ j := by
  unfold ε
  exact mul_lt_of_lt_one_right (δ_pos j) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (n_pos j)))

theorem δ_le (j : ℕ) : δ j ≤ θ j ^ 2 / 512 := by
  have hn := n_pos j
  have hsq : -(n j)^2-10 ≤ -(2*n j+9) := by nlinarith [sq_nonneg (n j-1)]
  calc δ j ≤ Real.exp (-(2*n j+9)) := Real.exp_le_exp.mpr hsq
    _ = (Real.exp (-1))^(2*(j+1)+9) := by
      rw [← Real.exp_nat_mul]; congr 1; unfold n; push_cast; ring
    _ ≤ (1/2:ℝ)^(2*(j+1)+9) := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [Real.exp_neg,← one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.exp_one_gt_two.le
    _ = θ j^2/512 := by unfold θ; rw [pow_add,mul_comm 2 (j+1),pow_mul]; norm_num <;> ring

theorem δ_small (j : ℕ) : δ j < D j/4 := by
  have h := δ_le j
  unfold D
  have ht := θ_pos j
  have hm := θ_le j
  nlinarith [mul_le_mul_of_nonneg_left hm ht.le]

theorem δ_lt_one (j : ℕ) : δ j < 1 := by
  unfold δ; apply Real.exp_lt_one_iff.mpr; nlinarith [sq_nonneg (n j)]

theorem ε_lt_one (j : ℕ) : ε j < 1 := (ε_lt_δ j).trans (δ_lt_one j)

theorem log_ratio (j : ℕ) : Real.log (δ j/ε j)=n j := by
  have he := ε_pos j
  rw [Real.log_div (δ_pos j).ne' he.ne',ε,Real.log_mul (δ_pos j).ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

theorem theta_gap {i j : ℕ} (h : i<j) : θ j ≤ θ i / 2 := by
  calc θ j ≤ (1/2:ℝ)^(i+2) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = θ i / 2 := by unfold θ; rw [show i+2=i+1+1 by omega,pow_succ]; ring

theorem disjoint_E : Pairwise (fun i j => Disjoint (E i) (E j)) := by
  have aux (i j : ℕ) (hij : i<j) : Disjoint (E i) (E j) := by
    have hgap := theta_gap hij
    have hi := θ_pos i
    have hb : θ j+D j ≤ θ i-D i := by unfold D; linarith
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge (hy.2.le.trans hb)) hx.1
  intro i j h
  rcases lt_or_gt_of_ne h with h'|h'
  · exact aux i j h'
  · exact (aux j i h').symm

theorem J_subset_E (j : ℕ) : J j ⊆ E j := by
  intro t ht; obtain ⟨hl,hu⟩ := ht
  have h := δ_small j
  change θ j-D j < t ∧ t < θ j+D j
  constructor <;> linarith [D_pos j]

theorem E_in_principal (j : ℕ) : E j ⊆ Ioo (-Real.pi) Real.pi := by
  intro t ht
  have hp := Real.pi_gt_three
  have h1 := θ_pos j
  have h2 := θ_le j
  obtain ⟨hl,hu⟩ := ht
  unfold D at hl hu
  constructor <;> linarith

theorem summable_theta : Summable θ := by
  have h : Summable (fun j : ℕ => (1/2:ℝ)^j * (1/2:ℝ)) := (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).mul_right (1/2:ℝ)
  exact h.congr (fun j => (pow_succ (1/2:ℝ) j).symm)

theorem δ_le_theta (j : ℕ) : δ j ≤ θ j := by
  calc δ j ≤ θ j^2/512 := δ_le j
    _ ≤ θ j := by
      have hh := mul_le_mul_of_nonneg_left (θ_le j) (θ_pos j).le
      rw [pow_two]
      linarith [θ_pos j]

theorem summable_delta : Summable δ := summable_theta.of_nonneg_of_le (fun j => (δ_pos j).le) δ_le_theta

theorem summable_tail : Summable (fun j => δ j / D j) := by
  refine (summable_theta.mul_left (1/32:ℝ)).of_nonneg_of_le (fun j => div_nonneg (δ_pos j).le (D_pos j).le) ?_
  intro j
  apply (div_le_iff₀ (D_pos j)).mpr
  unfold D
  calc δ j ≤ θ j^2/512 := δ_le j
    _ = _ := by ring

theorem summable_exp_height (B : ℝ) : Summable (fun j => δ j * Real.exp (B*n j)) := by
  have hs : Summable (fun j : ℕ => Real.exp (-n j)) := by
    have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have he' : 0≤Real.exp (-1) := (Real.exp_pos _).le
    have heq : (fun j : ℕ => Real.exp (-n j)) = fun j => (Real.exp (-1))^j * Real.exp (-1) := by
      funext j
      rw [← Real.exp_nat_mul,← Real.exp_add]
      congr 1; unfold n; ring
    rw [heq]
    exact (summable_geometric_of_lt_one he' he).mul_right _
  refine Summable.of_norm_bounded_eventually hs ?_
  obtain ⟨N,hN⟩ := exists_nat_gt (max B 0 + 1)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop N] with j hj
  have hjr : (N:ℝ)≤j := by exact_mod_cast hj
  have hB : B+1 ≤ n j := by unfold n; linarith [le_max_left B 0]
  have hnj := n_pos j
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (δ_pos j).le (Real.exp_pos _).le),δ,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hB hnj.le]
end AV

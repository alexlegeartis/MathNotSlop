import Geometric
open Set Finset Filter
open scoped BigOperators Topology
namespace Kolyada
noncomputable section

def a (j : ℕ) : ℝ := dy j
def r (j : ℕ) : ℝ := dy j/64
def count (j : ℕ) : ℕ := 4^j
def scale (j i : ℕ) : ℝ := r j*dy i
def start (j : ℕ) : ℝ := (3/4)*(1-dy j)
def c (j : ℕ) : ℝ := start j+3*r j
def u (j : ℕ) : ℝ := start j+9*r j
def v (j : ℕ) : ℝ := start j+18*r j
def diamSum (j : ℕ) : ℝ := ∑ i ∈ range (count j), scale j i
def drop (j : ℕ) : ℝ := 4*a j*diamSum j
def b (j : ℕ) : ℝ := a j*diamSum j/(2*r j)
def connector (j : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range (count j), atom (a j) (scale j i) (c j) x
def bump (j : ℕ) (x : ℝ) : ℝ := atom (b j) (r j) (u j) x-atom (b j) (r j) (v j) x
def loss (j : ℕ) (x : ℝ) : ℝ := connector j x-bump j x
def slope (j : ℕ) : ℝ := a j*(count j:ℝ)
def eps (j : ℕ) : ℝ := r j*dy (count j+1)

theorem a_pos (j : ℕ) : 0 < a j := dy_pos j
theorem r_pos (j : ℕ) : 0 < r j := by unfold r; exact div_pos (dy_pos _) (by norm_num)
theorem scale_pos (j i : ℕ) : 0 < scale j i := mul_pos (r_pos _) (dy_pos _)
theorem scale_le (j i : ℕ) : scale j i ≤ r j := mul_le_of_le_one_right (r_pos _).le (dy_le_one _)
theorem count_pos (j : ℕ) : 0 < count j := by unfold count; positivity
theorem slope_eq (j : ℕ) : slope j = (2:ℝ)^j := by
  unfold slope a dy count
  push_cast
  rw [← mul_pow]
  norm_num

theorem slope_pos (j : ℕ) : 0 < slope j := by rw [slope_eq]; positivity
theorem eps_pos (j : ℕ) : 0 < eps j := mul_pos (r_pos _) (dy_pos _)
theorem eps_le_scale {j i : ℕ} (hi : i < count j) : eps j ≤ scale j i/2 := by
  unfold eps scale
  rw [dy_succ]
  have h := mul_le_mul_of_nonneg_left (dy_mono (show i ≤ count j by omega)) (r_pos j).le
  linarith
theorem eps_le_r (j : ℕ) : eps j ≤ r j/2 := by
  have he := eps_le_scale (j:=j) (i:=0) (count_pos j)
  exact he.trans (by linarith [scale_le j 0])

theorem start_zero : start 0=0 := by norm_num [start,dy]
theorem start_succ (j : ℕ) : start (j+1)=start j+24*r j := by
  unfold start r
  rw [dy_succ]
  ring

theorem start_mono : Monotone start := by
  intro i j hij
  unfold start
  linarith [dy_mono hij]

theorem start_nonneg (j : ℕ) : 0 ≤ start j := by
  rw [← start_zero]
  exact start_mono (Nat.zero_le _)

theorem start_lt (j : ℕ) : start j < 3/4 := by unfold start; linarith [dy_pos j]

theorem c_pos (j : ℕ) : 0 < c j := by unfold c; linarith [start_nonneg j,r_pos j]
theorem local_inside (j : ℕ) : 0 < c j-eps j ∧ c j+eps j < start (j+1) := by
  unfold c
  rw [start_succ]
  constructor <;> linarith [start_nonneg j,r_pos j,eps_le_r j]

theorem diamSum_pos (j : ℕ) : 0 < diamSum j := by
  unfold diamSum
  apply Finset.sum_pos
  · intro i _; exact scale_pos _ _
  · exact ⟨0,mem_range.mpr (count_pos _)⟩

theorem diamSum_le (j : ℕ) : diamSum j ≤ 2*r j := by
  unfold diamSum scale
  rw [← mul_sum]
  have := mul_le_mul_of_nonneg_left (dy_sum_le (count j)) (r_pos j).le
  linarith

theorem drop_pos (j : ℕ) : 0 < drop j := by unfold drop; have := a_pos j; have := diamSum_pos j; positivity
theorem drop_le (j : ℕ) : drop j ≤ a j/8 := by
  unfold drop
  have h := mul_le_mul_of_nonneg_left (diamSum_le j) (show 0 ≤ 4*a j by linarith [a_pos j])
  have hr : r j ≤ 1/64 := by unfold r; linarith [dy_le_one j]
  have h2 := mul_le_mul_of_nonneg_left hr (show 0 ≤ 8*a j by linarith [a_pos j])
  linarith
theorem b_pos (j : ℕ) : 0 < b j := by unfold b; have := a_pos j; have := diamSum_pos j; have := r_pos j; positivity
theorem b_le (j : ℕ) : b j ≤ a j := by
  unfold b
  apply (div_le_iff₀ (show 0 < 2*r j by linarith [r_pos j])).2
  exact mul_le_mul_of_nonneg_left (diamSum_le j) (a_pos j).le

theorem b_drop (j : ℕ) : 4*b j*r j = drop j/2 := by
  unfold b drop
  field_simp [(r_pos j).ne']
  <;> ring

theorem connector_bounds (j : ℕ) (x : ℝ) : 0 ≤ connector j x ∧ connector j x ≤ drop j := by
  unfold connector drop
  have he (i : ℕ) := S_range ((x-c j)/scale j i)
  have hz (i : ℕ) : 0 ≤ a j*scale j i := mul_nonneg (a_pos _).le (scale_pos _ _).le
  constructor
  · exact sum_nonneg (fun i _ => mul_nonneg (hz i) (he i).1)
  · calc
      _ ≤ ∑ i ∈ range (count j), (a j*scale j i)*4 :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (he i).2 (hz i))
      _ = _ := by unfold diamSum; rw [mul_sum]; apply sum_congr rfl; intro i _; ring

theorem connector_left {j : ℕ} {x : ℝ} (hx : x ≤ start j) : connector j x = 0 := by
  unfold connector atom
  apply sum_eq_zero
  intro i _
  rw [S_left ((div_le_iff₀ (scale_pos _ _)).2 (by
    unfold c
    linarith [scale_le j i]))]
  ring

theorem connector_right {j : ℕ} {x : ℝ} (hx : start j+6*r j ≤ x) : connector j x = drop j := by
  unfold connector atom drop diamSum
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [S_right ((le_div_iff₀ (scale_pos _ _)).2 (by unfold c; linarith [scale_le j i]))]
  ring

theorem bump_bounds (j : ℕ) (x : ℝ) : 0 ≤ bump j x ∧ bump j x ≤ drop j/2 := by
  unfold bump atom
  have he := S_range ((x-u j)/r j)
  have he' := S_range ((x-v j)/r j)
  have hb : 0 ≤ b j*r j := mul_nonneg (b_pos j).le (r_pos j).le
  have hbd := b_drop j
  by_cases hx : x ≤ start j+15*r j
  · have hs : S ((x-v j)/r j)=0 := S_left ((div_le_iff₀ (r_pos _)).2 (by unfold v; linarith))
    rw [hs,mul_zero,sub_zero]
    constructor
    · exact mul_nonneg hb he.1
    · nlinarith [mul_le_mul_of_nonneg_left he.2 hb]
  · have hs : S ((x-u j)/r j)=4 := S_right ((le_div_iff₀ (r_pos _)).2 (by unfold u; linarith [r_pos j]))
    rw [hs]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left he'.2 hb]
    · nlinarith [mul_nonneg hb he'.1]

theorem bump_left {j : ℕ} {x : ℝ} (hx : x ≤ start j+6*r j) : bump j x=0 := by
  unfold bump atom
  rw [S_left ((div_le_iff₀ (r_pos _)).2 (by unfold u; linarith)),
    S_left ((div_le_iff₀ (r_pos _)).2 (by unfold v; linarith [r_pos j]))]
  ring

theorem bump_right {j : ℕ} {x : ℝ} (hx : start j+21*r j ≤ x) : bump j x=0 := by
  unfold bump atom
  rw [S_right ((le_div_iff₀ (r_pos _)).2 (by unfold u; linarith [r_pos j])),
    S_right ((le_div_iff₀ (r_pos _)).2 (by unfold v; linarith))]
  ring

theorem bump_top {j : ℕ} {x : ℝ} (hl : start j+12*r j ≤ x) (hu : x ≤ start j+15*r j) :
    bump j x = drop j/2 := by
  unfold bump atom
  rw [S_right ((le_div_iff₀ (r_pos _)).2 (by unfold u; linarith)),
    S_left ((div_le_iff₀ (r_pos _)).2 (by unfold v; linarith))]
  calc
    _ = 4*b j*r j := by ring
    _ = _ := b_drop j

theorem loss_bounds (j : ℕ) (x : ℝ) : 0 ≤ loss j x ∧ loss j x ≤ drop j := by
  unfold loss
  have hc := connector_bounds j x
  have hb := bump_bounds j x
  by_cases hx : x ≤ start j+6*r j
  · rw [bump_left hx,sub_zero]; exact hc
  · rw [connector_right (by linarith)]
    constructor <;> linarith [hb.1,hb.2,drop_pos j]

theorem loss_left {j : ℕ} {x : ℝ} (hx : x ≤ start j) : loss j x=0 := by
  unfold loss
  rw [connector_left hx,bump_left (by linarith [r_pos j])]
  ring

theorem loss_right {j : ℕ} {x : ℝ} (hx : start (j+1) ≤ x) : loss j x=drop j := by
  rw [start_succ] at hx
  unfold loss
  rw [connector_right (by linarith [r_pos j]),bump_right (by linarith [r_pos j]),sub_zero]

theorem connector_cont (j : ℕ) : Continuous (connector j) := by
  unfold connector
  exact continuous_finsetSum _ (fun i _ => atom_cont _ _ _)

theorem bump_cont (j : ℕ) : Continuous (bump j) :=
  (atom_cont _ _ _).sub (atom_cont _ _ _)
theorem loss_cont (j : ℕ) : Continuous (loss j) := (connector_cont j).sub (bump_cont j)
end
end Kolyada

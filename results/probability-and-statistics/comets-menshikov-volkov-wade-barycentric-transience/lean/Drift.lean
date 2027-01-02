import Base
import Moments
namespace CMVW
open Real
variable {n : ℕ} {y : ℝ}
lemma avg_cut (f : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    avg (fun i => f (next n y (step y i))) =
    (if y<K then (3:ℝ)/4 else if K<y then 1/4 else 1/2)*f (next n y 1) +
    (1-(if y<K then (3:ℝ)/4 else if K<y then 1/4 else 1/2))*f (next n y (-1)) := by
  by_cases a : y<K <;> by_cases b : K<y <;>
    norm_num [avg,Fin.sum_univ_succ,step,a,b] <;> ring
lemma jump (hn : 1 ≤ n) (hy : |y| ≤ ((n:ℝ)-1)/2) {d : ℝ} (hd : |d| ≤ 1) :
    |next n y d - y| ≤ 2 := by
  have h : (0:ℝ)<n+1 := by positivity
  have dn := abs_le.mp hd
  have yn := abs_le.mp hy
  unfold next
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, div_mul_eq_mul_div,
    le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left dn.1 (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left dn.2 (Nat.cast_nonneg (α:=ℝ) n)]
lemma exc_jump {z : ℝ → ℝ} (hz : z=W ∨ z=V) {x : ℝ} (h : |x-y| ≤ 2) :
    |z x-z y| ≤ 2 := by
  obtain ⟨l,u⟩ := abs_le.mp h
  rcases hz with rfl|rfl <;> simp only [W,V,abs_le,max_def] <;> split_ifs <;> constructor <;> linarith
noncomputable def prob (y : ℝ) : ℝ := if y<K then 3/4 else if K<y then 1/4 else 1/2
lemma prob_bounds (y : ℝ) : 0 ≤ prob y ∧ prob y ≤ 1 := by unfold prob; split_ifs <;> norm_num
lemma drift2 {z : ℝ → ℝ} (hz : z=W ∨ z=V) (hn : 801 ≤ n)
    (hy : |y| ≤ ((n:ℝ)-1)/2) (h : 2 ≤ z y) :
    prob y*(z (next n y 1)-z y)+(1-prob y)*(z (next n y (-1))-z y) ≤ -1/4 := by
  have hp := abs_le.mp (jump (by omega : 1≤n) hy (d:=1) (by norm_num))
  have hm := abs_le.mp (jump (by omega : 1≤n) hy (d:=-1) (by norm_num))
  have nn : (801:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ)<n+1 := by positivity
  rcases hz with rfl|rfl
  · have l : y ≤ K-2 := by unfold W at h; rcases le_max_iff.mp h with h|h <;> linarith
    rw [prob,if_pos (by linarith : y<K)]
    unfold W
    rw [max_eq_left (by linarith : 0 ≤ K-next n y 1),max_eq_left (by linarith : 0 ≤ K-y),
      max_eq_left (by linarith : 0 ≤ K-next n y (-1))]
    unfold next K at *
    field_simp
    linarith
  · have l : K+2 ≤ y := by unfold V at h; rcases le_max_iff.mp h with h|h <;> linarith
    rw [prob,if_neg (by linarith : ¬ y<K),if_pos (by linarith : K<y)]
    unfold V
    rw [max_eq_left (by linarith : 0 ≤ next n y 1-K),max_eq_left (by linarith : 0 ≤ y-K),
      max_eq_left (by linarith : 0 ≤ next n y (-1)-K)]
    unfold next K at *
    field_simp
    linarith
end CMVW

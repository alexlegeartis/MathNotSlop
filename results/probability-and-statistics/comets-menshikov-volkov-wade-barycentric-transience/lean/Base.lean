import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
namespace CMVW
open Finset
noncomputable section
def K : ℝ := 200
def W (y : ℝ) : ℝ := max (K-y) 0
def V (y : ℝ) : ℝ := max (y-K) 0
def step (y : ℝ) (i : Fin 4) : ℝ :=
  if i.val < (if y<K then 3 else if K<y then 1 else 2) then 1 else -1
def next (n : ℕ) (y d : ℝ) : ℝ := (n:ℝ)/((n:ℝ)+1)*(y+d)
def avg (f : Fin 4 → ℝ) : ℝ := (∑ i,f i)/4
lemma avg_const (c : ℝ) : avg (fun _=>c)=c := by simp [avg]
lemma avg_add (f g : Fin 4→ℝ) : avg (fun i=>f i+g i)=avg f+avg g := by
  unfold avg; rw [sum_add_distrib,add_div]
lemma avg_sub (f g : Fin 4→ℝ) : avg (fun i=>f i-g i)=avg f-avg g := by
  unfold avg; rw [sum_sub_distrib,sub_div]
lemma avg_mul (a : ℝ) (f : Fin 4→ℝ) : avg (fun i=>a*f i)=a*avg f := by
  unfold avg; rw [←mul_sum]; ring
lemma avg_mono {f g : Fin 4→ℝ} (h : ∀ i,f i≤g i) : avg f≤avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _=>h i) (by norm_num)
lemma step_cases (y : ℝ) (i : Fin 4) : step y i=1 ∨ step y i= -1 := by unfold step; by_cases h : i.val < (if y<K then 3 else if K<y then 1 else 2) <;> simp [h]
lemma step_abs (y : ℝ) (i : Fin 4) : |step y i|=1 := by rcases step_cases y i with h|h <;> norm_num [h]
lemma step_sq (y : ℝ) (i : Fin 4) : step y i^2=1 := by rcases step_cases y i with h|h <;> norm_num [h]
lemma delta_mean (y : ℝ) : avg (step y) =
    if y<K then 1/2 else if K<y then -1/2 else 0 := by
  rcases lt_trichotomy y K with h|h|h
  · norm_num [avg,step,h,Fin.sum_univ_succ]
  · subst y; norm_num [avg,step,Fin.sum_univ_succ]
  · norm_num [avg,step,h,not_lt_of_ge h.le,Fin.sum_univ_succ]
lemma delta_sq (y : ℝ) : avg (fun i => (step y i)^2)=1 := by simp only [step_sq,avg_const]
lemma W_nonneg (y : ℝ) : 0≤W y := le_max_right _ _
lemma V_nonneg (y : ℝ) : 0≤V y := le_max_right _ _
lemma lower_y (y : ℝ) : K-W y≤y := by unfold W; linarith [le_max_left (K-y) 0]
lemma abs_y (y : ℝ) : |y|≤K+W y+V y := by unfold W V K; rw [abs_le]; constructor <;> linarith [le_max_left (200-y) (0:ℝ),le_max_left (y-200) (0:ℝ),le_max_right (200-y) (0:ℝ),le_max_right (y-200) (0:ℝ)]
end
end CMVW

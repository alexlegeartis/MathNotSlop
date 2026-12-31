import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

noncomputable section
open Set Finset
open scoped BigOperators
namespace CMP

abbrev V (n:ℕ) := Fin n → ℝ
abbrev QV (n:ℕ) := Fin n → ℚ

def dot {n:ℕ} (u v:V n) : ℝ := ∑ i, u i*v i

def l1 {n:ℕ} (u:V n) : ℝ := ∑ i, |u i|

def sgn (x:ℝ) : ℝ := if x<0 then -1 else if 0<x then 1 else 0

lemma sgn_abs (x:ℝ) : sgn x*x=|x| := by
  unfold sgn
  split
  · rw [abs_of_neg ‹_›]; ring
  · split
    · rw [abs_of_pos ‹_›]; ring
    · have hx:x=0:=by linarith
      simp [hx]

lemma abs_sgn (x:ℝ) : |sgn x|≤1 := by
  unfold sgn
  split
  · norm_num
  · split <;> norm_num

lemma dot_comm {n:ℕ} (u v:V n) : dot u v=dot v u := by unfold dot; simp [mul_comm]

@[simp] lemma dot_zero {n:ℕ} (u:V n) : dot u 0=0 := by simp [dot]
@[simp] lemma zero_dot {n:ℕ} (u:V n) : dot 0 u=0 := by simp [dot]

lemma dot_add {n:ℕ} (u v w:V n) : dot u (v+w)=dot u v+dot u w := by
  unfold dot; simp [mul_add,Finset.sum_add_distrib]

lemma add_dot {n:ℕ} (u v w:V n) : dot (u+v) w=dot u w+dot v w := by
  simp [dot,add_mul,Finset.sum_add_distrib]

lemma dot_smul {n:ℕ} (u v:V n) (r:ℝ) : dot u (r•v)=r*dot u v := by
  simp [dot,Finset.mul_sum,mul_left_comm]

lemma smul_dot {n:ℕ} (u v:V n) (r:ℝ) : dot (r•u) v=r*dot u v := by
  rw [dot_comm,dot_smul,dot_comm v u]

lemma dot_sub {n:ℕ} (u v w:V n) : dot u (v-w)=dot u v-dot u w := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]

lemma l1_nonneg {n:ℕ} (v:V n) : 0≤l1 v := Finset.sum_nonneg fun _ _=>abs_nonneg _

lemma abs_le_l1 {n:ℕ} (v:V n) (i:Fin n) : |v i|≤l1 v :=
  by unfold l1; exact Finset.single_le_sum (f:=fun i=>|v i|) (fun _ _=>abs_nonneg _) (Finset.mem_univ i)

lemma l1_eq_zero_iff {n:ℕ} (v:V n) : l1 v=0 ↔ v=0 := by
  constructor
  · intro h; funext i
    have hi := abs_le_l1 v i
    rw [h] at hi
    exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
  · rintro rfl; simp [l1]

lemma l1_add_le {n:ℕ} (u v:V n) : l1 (u+v)≤l1 u+l1 v := by
  unfold l1; rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _=>abs_add_le (u i) (v i)

lemma l1_smul {n:ℕ} (u:V n) (r:ℝ) : l1 (r•u)=|r| * l1 u := by
  simp [l1,abs_mul,Finset.mul_sum]

lemma dot_abs_bound {n:ℕ} (u v:V n) : |dot u v|≤l1 u*‖v‖ := by
  calc
    _ ≤ ∑ i, |u i*v i|:=Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |u i| * |v i| :=by simp [abs_mul]
    _ ≤ ∑ i, |u i| * ‖v‖:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) (abs_nonneg _)
    _ = _:=by rw [l1,Finset.sum_mul]

lemma dot_sign {n:ℕ} (u:V n) : dot u (fun i=>sgn (u i))=l1 u := by
  simp only [dot,l1]
  exact Finset.sum_congr rfl fun i _=>by rw [mul_comm,sgn_abs]

lemma sign_norm {n:ℕ} (u:V n) : ‖(fun i=>sgn (u i))‖≤1 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  simpa [Real.norm_eq_abs] using abs_sgn (u i)

lemma continuous_dot_left {n:ℕ} (v:V n) : Continuous (fun u:V n=>dot u v) := by
  unfold dot
  fun_prop

lemma continuous_dot_right {n:ℕ} (u:V n) : Continuous (dot u) := by
  unfold dot
  fun_prop

lemma continuous_l1 {n:ℕ} : Continuous (l1 : V n→ℝ) := by
  unfold l1
  fun_prop

lemma linear_function_rep {n:ℕ} (f:StrongDual ℝ (V n)) :
    ∃ u:V n, ∀ v:V n,f v=dot u v := by
  let u:V n:=fun i=>f (Pi.single i 1)
  refine ⟨u,?_⟩
  intro v
  have he : v = ∑ i:Fin n, (v i) • Pi.single i (1:ℝ) := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  calc
    f v = f (∑ i:Fin n, (v i) • Pi.single i (1:ℝ)) := congrArg f he
    _ = ∑ i, f ((v i) • Pi.single i (1:ℝ)) := map_sum f _ _
    _ = _ := by unfold dot u; simp [mul_comm]

def mv {m n:ℕ} (D:Fin m→Fin n→ℝ) (v:V n) : V m :=
    fun i=>dot (D i) v

def tv {m n:ℕ} (D:Fin m→Fin n→ℝ) (a:V m) : V n :=
    fun j=>∑ i, D i j*a i

lemma transpose_dot {m n:ℕ} (D:Fin m→Fin n→ℝ) (a:V m) (v:V n) :
    dot (tv D a) v=dot a (mv D v) := by
  simp only [dot,tv,mv]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext i
  congr 1
  funext j
  ring

@[simp] lemma mv_zero {m n:ℕ} (D:Fin m→Fin n→ℝ) : mv D 0=0 := by funext i; simp [mv]
@[simp] lemma tv_zero {m n:ℕ} (D:Fin m→Fin n→ℝ) : tv D 0=0 := by funext i; simp [tv]

lemma tv_add {m n:ℕ} (D:Fin m→Fin n→ℝ) (a b:V m) : tv D (a+b)=tv D a+tv D b := by
  funext j; simp [tv,mul_add,Finset.sum_add_distrib]

lemma tv_smul {m n:ℕ} (D:Fin m→Fin n→ℝ) (a:V m) (t:ℝ) : tv D (t•a)=t•tv D a := by
  funext j; simp [tv,Finset.mul_sum,mul_left_comm]

lemma continuous_mv {m n:ℕ} (D:Fin m→Fin n→ℝ) : Continuous (mv D) := by
  apply continuous_pi
  intro i
  exact continuous_dot_right (D i)

lemma continuous_tv {m n:ℕ} (D:Fin m→Fin n→ℝ) : Continuous (tv D) := by
  apply continuous_pi
  intro i
  unfold tv
  fun_prop

end CMP

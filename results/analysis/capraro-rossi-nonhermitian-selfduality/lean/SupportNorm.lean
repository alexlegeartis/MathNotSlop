import Polar
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace Radius269
open Set Complex
open scoped ComplexConjugate Topology
lemma K_compact : IsCompact K := by
  apply (isCompact_closedBall (0:V) 1).of_isClosed_subset K_adm.cl
  intro x hx
  have a : normSq x.1 ≤ 1 := (le_add_of_nonneg_right (normSq_nonneg x.2)).trans (K_sq x hx)
  have b : normSq x.2 ≤ 1 := (le_add_of_nonneg_left (normSq_nonneg x.1)).trans (K_sq x hx)
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  exact ⟨sq_le_norm1 a,sq_le_norm1 b⟩
lemma argmax_exists (x : V) : ∃ y∈K, ∀ z∈K, ‖form x z‖ ≤ ‖form x y‖ := by
  obtain ⟨y,hy,hmax⟩ := K_compact.exists_isMaxOn K_nonempty (form_cont2 x).norm.continuousOn
  exact ⟨y,hy,fun z hz => hmax hz⟩
noncomputable def argmax (x : V) : V := Classical.choose (argmax_exists x)
lemma argmax_mem x : argmax x∈K := (Classical.choose_spec (argmax_exists x)).1
noncomputable def n (x : V) : ℝ := ‖form x (argmax x)‖
lemma n_nn x : 0 ≤ n x := norm_nonneg _
lemma le_n (x y : V) (hy : y∈K) : ‖form x y‖ ≤ n x := (Classical.choose_spec (argmax_exists x)).2 y hy
lemma n_le (x : V) (a : ℝ) (H : ∀ y∈K, ‖form x y‖ ≤ a) : n x≤a :=
  H _ (argmax_mem x)
lemma n_unit (x : V) : n x ≤ 1 ↔ x∈K := by
  constructor
  · intro hn
    exact polar_full x (fun y hy => (le_n x y hy).trans hn)
  · intro hx
    exact K_adm.pair x hx _ (argmax_mem x)
lemma n_zero : n 0 = 0 := by simp [n]
lemma n_zero_iff x : n x=0 ↔ x=0 := by
  constructor
  · intro hx
    have a := le_n x _ K_e1
    have b := le_n x _ K_e2
    rw [hx,form_axis1,Complex.norm_conj] at a
    rw [hx,form_axis2,Complex.norm_conj] at b
    have E := norm_eq_zero.mp (le_antisymm a (norm_nonneg _))
    have F := norm_eq_zero.mp (le_antisymm b (norm_nonneg _))
    have e1 : x.1=0 := by linear_combination (E+F)/2
    have e2 : x.2=0 := by linear_combination (F-E)/2
    exact Prod.ext e1 e2
  · rintro rfl; exact n_zero
lemma n_smul (c : ℂ) (x : V) : n (c • x) = ‖c‖*n x := by
  apply le_antisymm
  · apply n_le
    intro y hy
    rw [norm_smul1_form]
    exact mul_le_mul_of_nonneg_left (le_n x y hy) (norm_nonneg _)
  · have H := le_n (c • x) (argmax x) (argmax_mem x)
    rwa [norm_smul1_form] at H
lemma n_add (x y : V) : n (x+y) ≤ n x+n y := by
  apply n_le
  intro z hz
  rw [form_add1]
  exact (norm_add_le _ _).trans (add_le_add (le_n x z hz) (le_n y z hz))
lemma n_pair (x y : V) : ‖form x y‖ ≤ n x*n y := by
  by_cases hy : y=0
  · subst y; simp [n_zero]
  have hn : 0 < n y := lt_of_le_of_ne (n_nn _) (Ne.symm (fun e => hy ((n_zero_iff y).mp e)))
  let c : ℂ := ((1/n y:ℝ):ℂ)
  have hc : ‖c‖=1/n y := by simp [c,hn.le]
  have e : n (c • y)=1 := by rw [n_smul,hc,div_mul_cancel₀ _ hn.ne']
  have mem : c • y∈K := (n_unit _).mp e.le
  have H := le_n x _ mem
  rw [norm_smul2_form,hc] at H
  apply (div_le_iff₀ hn).mp
  simpa [div_eq_mul_inv,mul_comm] using H
lemma n_att (x : V) : ∃ y, n y ≤ 1 ∧ ‖form x y‖=n x :=
  ⟨argmax x,(n_unit _).mpr (argmax_mem x),rfl⟩
lemma n_e1 : n (1,0) = 1 := by
  apply le_antisymm ((n_unit _).mpr K_e1)
  have H := le_n (1,0) (1,0) K_e1
  simpa [form] using H
lemma n_e2 : n (0,1) = 1 := by
  apply le_antisymm ((n_unit _).mpr K_e2)
  have H := le_n (0,1) (0,1) K_e2
  simpa [form] using H
lemma n_sum : n (((1,0) : V)+((0,1) : V)) = 2 := by
  apply le_antisymm
  · simpa only [n_e1,n_e2,one_add_one_eq_two] using n_add (1,0) (0,1)
  have H := le_n (((1,0) : V)+((0,1) : V)) (0,1) K_e2
  norm_num [form] at H
  simpa using H
lemma n_diff : n (((1,0) : V)-((0,1) : V)) = 2 := by
  have E : n (-((0,1) : V)) = 1 := by
    rw [show -((0,1) : V)=(-1:ℂ) • ((0,1) : V) by simp,n_smul,n_e2]
    simp
  apply le_antisymm
  · simpa only [sub_eq_add_neg,n_e1,E,one_add_one_eq_two] using n_add (1,0) (-((0,1) : V))
  have H := le_n (((1,0) : V)-((0,1) : V)) (1,0) K_e1
  norm_num [form] at H
  simpa using H
lemma parallelogram_fails :
    n (((1,0) : V)+((0,1) : V))^2 + n (((1,0) : V)-((0,1) : V))^2 ≠ 2*n (1,0)^2 + 2*n (0,1)^2 := by
  rw [n_sum,n_diff,n_e1,n_e2]; norm_num
end Radius269

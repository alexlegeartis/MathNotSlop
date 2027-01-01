import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open MvPolynomial Finset
open scoped BigOperators Classical
namespace GS
noncomputable section

def axis {σ : Type*} (a : σ→ℝ) (i : σ) : σ→ℝ := fun k=>if k=i then a k else 0
def axes {σ : Type*} (a : σ→ℝ) (i j : σ) : σ→ℝ := fun k=>if k=i ∨ k=j then a k else 0

lemma eval_vars {σ : Type*} {p : MvPolynomial σ ℝ} {a b : σ→ℝ}
    (h : ∀ i∈p.vars,a i=b i) : MvPolynomial.eval a p=MvPolynomial.eval b p := by
  exact eval₂Hom_congr' rfl (fun i hi _=>h i hi) rfl

lemma factor_disjoint {σ : Type*} {P p q : MvPolynomial σ ℝ}
    (hP : ∀ i,P.degreeOf i≤1) (hp : p≠0) (hq : q≠0) (he : P=p*q) :
    Disjoint p.vars q.vars := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have H := hP i
  rw [he,degreeOf_mul_eq hp hq] at H
  have H1 := (mem_vars_iff_degreeOf_ne_zero.mp hi)
  have H2 := (mem_vars_iff_degreeOf_ne_zero.mp hj)
  omega

lemma vars_nonempty_of_nonunit {σ : Type*} {p : MvPolynomial σ ℝ}
    (hp : MvPolynomial.eval (fun _=>0) p≠0) (hu : ¬IsUnit p) : p.vars.Nonempty := by
  by_contra! h
  have H := vars_eq_empty_iff_eq_C.mp h
  apply hu
  rw [H]
  apply IsUnit.map
  rw [H,eval_C] at hp
  exact isUnit_iff_ne_zero.mpr hp

lemma eval_axes_left {σ : Type*} {p : MvPolynomial σ ℝ} {i j : σ}
    (hj : j∉p.vars) (a : σ→ℝ) : MvPolynomial.eval (axes a i j) p=MvPolynomial.eval (axis a i) p := by
  apply eval_vars
  intro k hk
  have H : k≠j := fun e=>hj (e ▸ hk)
  simp [axes,axis,H]
lemma eval_axes_right {σ : Type*} {p : MvPolynomial σ ℝ} {i j : σ}
    (hi : i∉p.vars) (a : σ→ℝ) : MvPolynomial.eval (axes a i j) p=MvPolynomial.eval (axis a j) p := by
  apply eval_vars
  intro k hk
  have H : k≠i := fun e=>hi (e ▸ hk)
  simp [axes,axis,H]

/-- A multiaffine polynomial with nonzero origin/axis values but zero on every
    such pair of coordinate axes cannot have nonconstant factors on disjoint
    variable sets. This avoids extracting individual polynomial coefficients. -/
theorem irreducible_axis_test {σ : Type*} {P : MvPolynomial σ ℝ} (a : σ→ℝ)
    (hMA : ∀ i,P.degreeOf i≤1) (h0 : MvPolynomial.eval (fun _=>0) P≠0)
    (hA : ∀ i,MvPolynomial.eval (axis a i) P≠0)
    (hPair : ∀ i j,i≠j → MvPolynomial.eval (axes a i j) P=0)
    (hσ : ∃ i j : σ,i≠j) : Irreducible P := by
  refine ⟨?_,?_⟩
  · intro hu
    obtain ⟨i,j,hij⟩:=hσ
    have H:=hu.map (MvPolynomial.eval (axes a i j))
    rw [hPair i j hij] at H
    exact not_isUnit_zero H
  · intro p q he
    have hPQ : MvPolynomial.eval (fun _=>0) p * MvPolynomial.eval (fun _=>0) q≠0 := by
      simpa only [he,map_mul] using h0
    by_contra! h
    obtain ⟨i,hi⟩:=vars_nonempty_of_nonunit (left_ne_zero_of_mul hPQ) h.1
    obtain ⟨j,hj⟩:=vars_nonempty_of_nonunit (right_ne_zero_of_mul hPQ) h.2
    have hp : p≠0 := fun H=>left_ne_zero_of_mul hPQ (by simp [H])
    have hq : q≠0 := fun H=>right_ne_zero_of_mul hPQ (by simp [H])
    have hd:=factor_disjoint hMA hp hq he
    have hji : j∉p.vars := fun H=>Finset.disjoint_left.mp hd H hj
    have hij : i∉q.vars := fun H=>Finset.disjoint_left.mp hd hi H
    have Hneq : i≠j := fun e=>hji (e ▸ hi)
    have hPi : MvPolynomial.eval (axis a i) p≠0 := by
      apply left_ne_zero_of_mul
      simpa only [he,map_mul] using hA i
    have hQj : MvPolynomial.eval (axis a j) q≠0 := by
      apply right_ne_zero_of_mul
      simpa only [he,map_mul] using hA j
    have E:=hPair i j Hneq
    rw [he,map_mul,eval_axes_left hji,eval_axes_right hij] at E
    exact (mul_ne_zero hPi hQj) E

def factor (d : ℕ) (j : Fin d) : MvPolynomial (Fin d) ℝ :=
  1-C (d:ℝ)*X j

def Q (d : ℕ) : MvPolynomial (Fin d) ℝ :=
  C (1/(d:ℝ)) * ∑ i : Fin d,∏ j∈univ.erase i,factor d j

lemma factor_degree (d : ℕ) (i j : Fin d) :
    (factor d j).degreeOf i≤ (if i=j then 1 else 0) := by
  unfold factor
  calc
    _ ≤ max ((1:MvPolynomial (Fin d) ℝ).degreeOf i) ((C (d:ℝ)*X j).degreeOf i) :=
      degreeOf_sub_le _ _ _
    _ ≤ max 0 ((X j:MvPolynomial (Fin d) ℝ).degreeOf i) := by
      rw [degreeOf_one]
      exact max_le_max le_rfl (degreeOf_C_mul_le _ _ _)
    _ = _ := by rw [degreeOf_X]; simp

lemma Q_degree (d : ℕ) (i : Fin d) : (Q d).degreeOf i≤1 := by
  unfold Q
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_sum_le _ _ _).trans ?_)
  apply Finset.sup_le
  intro j hj
  refine (degreeOf_prod_le _ _ _).trans ?_
  calc
    _ ≤ ∑ k∈univ.erase j,if i=k then (1:ℕ) else 0 := sum_le_sum fun k hk=>factor_degree d i k
    _ ≤ ∑ k:Fin d,if i=k then (1:ℕ) else 0 :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _=>Nat.zero_le _)
    _ = 1 := by simp

lemma eval_factor (d : ℕ) (v : Fin d→ℝ) (j : Fin d) :
    MvPolynomial.eval v (factor d j)=1-(d:ℝ)*v j := by simp [factor]

lemma eval_Q_zero {d : ℕ} (hd : 0 < d) :
    MvPolynomial.eval (fun _=>0) (Q d)=1 := by
  have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  simp [Q,factor,hd',div_eq_mul_inv,mul_comm]

lemma eval_factor_axis_self {d : ℕ} (hd : 0 < d) (i : Fin d) :
    MvPolynomial.eval (axis (fun _=>1/(d:ℝ)) i) (factor d i)=0 := by
  rw [eval_factor]
  simp [axis,show (d:ℝ)≠0 by exact_mod_cast hd.ne']

lemma eval_Q_axis {d : ℕ} (hd : 0 < d) (i : Fin d) :
    MvPolynomial.eval (axis (fun _=>1/(d:ℝ)) i) (Q d)=1/(d:ℝ) := by
  unfold Q
  simp only [map_mul,eval_C,map_sum,map_prod]
  rw [sum_eq_single i]
  · have H : (∏ j∈univ.erase i,MvPolynomial.eval (axis (fun _=>1/(d:ℝ)) i) (factor d j))=1 := by
      apply prod_eq_one
      intro j hj
      rw [eval_factor]
      simp [axis,(mem_erase.mp hj).1]
    rw [H,mul_one]
  · intro j hj hji
    exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hji,mem_univ _⟩) (eval_factor_axis_self hd i)
  · simp

lemma eval_Q_axes {d : ℕ} (hd : 0 < d) {i j : Fin d} (hij : i≠j) :
    MvPolynomial.eval (axes (fun _=>1/(d:ℝ)) i j) (Q d)=0 := by
  unfold Q
  simp only [map_mul,eval_C,map_sum,map_prod]
  suffices H : (∑ k:Fin d,∏ l∈univ.erase k,MvPolynomial.eval (axes (fun _=>1/(d:ℝ)) i j) (factor d l))=0 by rw [H,mul_zero]
  apply sum_eq_zero
  intro k hk
  by_cases H : k=i
  · subst k
    apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩)
    rw [eval_factor]
    simp [axes,show (d:ℝ)≠0 by exact_mod_cast hd.ne']
  · apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm H,mem_univ _⟩)
    rw [eval_factor]
    simp [axes,show (d:ℝ)≠0 by exact_mod_cast hd.ne']

theorem Q_irreducible {d : ℕ} (hd : 2≤d) : Irreducible (Q d) := by
  have hD : 0 < d := by omega
  apply irreducible_axis_test (a:=fun _=>1/(d:ℝ)) (Q_degree d)
  · rw [eval_Q_zero hD]; norm_num
  · intro i
    rw [eval_Q_axis hD]
    positivity
  · intro i j hij
    exact eval_Q_axes hD hij
  · exact ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩

#print axioms Q_irreducible
end
end GS

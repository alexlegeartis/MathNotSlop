import Base
import Sharp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MvPolynomial.Eval
open Finset Set Finsupp
noncomputable section
namespace StochSep
namespace Simplex

def D (d : ℕ) : Set (Fin d→ℝ) := {x | (∀ i,0≤x i) ∧ ∑ i,x i≤1}
def bary {d : ℕ} (x : Fin d→ℝ) : Fin (d+1)→ℝ := Fin.cons (1-∑ i,x i) x
def X {d : ℕ} (x : Fin d→ℝ) : ℝ := ∏ j,bary x j
def Y {d : ℕ} (x : Fin d→ℝ) : ℝ := 1-∑ j,(bary x j)^2

theorem D_convex (d : ℕ) : Convex ℝ (D d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_,?_⟩
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · change (∑ i,(a*x i+b*y i))≤1
    rw [sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    calc
      _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by linarith

theorem bary_nonneg {d : ℕ} {x : Fin d→ℝ} (hx : x∈D d) (j : Fin (d+1)) :
    0≤bary x j := Fin.cases (sub_nonneg.mpr hx.2) (fun i=>hx.1 i) j
theorem bary_sum {d : ℕ} (x : Fin d→ℝ) : ∑ j,bary x j=1 := by
  rw [Fin.sum_univ_succ]
  simp [bary]

theorem bary_affine {d : ℕ} {ι : Type*} [Fintype ι] (t : ι→(Fin d→ℝ)) (a : ι→ℝ)
    (hs : ∑ i,a i=1) (j : Fin (d+1)) :
    bary (∑ i,a i • t i) j=∑ i,a i*bary (t i) j := by
  refine Fin.cases ?_ (fun j=>?_) j
  · simp only [bary,Fin.cons_zero,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    have H : (∑ i, a i*(1-∑ j,t i j))=(∑ i,a i)-(∑ i,a i*(∑ j,t i j)) := by
      simp only [mul_sub,mul_one,sum_sub_distrib]
    rw [H,hs]
    congr 1
    exact sum_congr rfl (fun i hi=>by rw [Finset.mul_sum])
  · simp [bary,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

def vertex {d : ℕ} (j : Fin (d+1)) : Fin d→ℝ := fun i=>if i.succ=j then 1 else 0

theorem vertex_mem {d : ℕ} (j : Fin (d+1)) : vertex j∈D d := by
  classical
  refine ⟨fun i=>by unfold vertex; split <;> norm_num,?_⟩
  refine Fin.cases ?_ (fun i=>?_) j
  · simp [vertex]
  · simp [vertex]

theorem bary_vertex {d : ℕ} (j k : Fin (d+1)) : bary (vertex j) k=if k=j then 1 else 0 := by
  classical
  refine Fin.cases ?_ (fun i=>?_) k
  · refine Fin.cases ?_ (fun i=>?_) j
    · simp [bary,vertex]
    · simp [bary,vertex,Ne.symm (Fin.succ_ne_zero i)]
  · simp [bary,vertex]

theorem Y_vertex {d : ℕ} (j : Fin (d+1)) : Y (vertex j)=0 := by
  unfold Y
  simp [bary_vertex]

theorem X_le_bary {d : ℕ} {x : Fin d→ℝ} (hx : x∈D d) (l : Fin (d+1)) :
    X x≤bary x l := Sharp.product _ (bary_nonneg hx) (bary_sum x) l

theorem Y_ge_omitted {d : ℕ} {x : Fin d→ℝ} (hx : x∈D d)
    {k l : Fin (d+1)} (hk : ∀ j,bary x j≤bary x k) (hn : l≠k) :
    bary x l≤Y x := Sharp.missing _ (bary_nonneg hx) (bary_sum x) k l hk hn

def coeff {d : ℕ} (_ : Fin (d+1)) : ℝ := 1/((d:ℝ)+1)
def middle (d : ℕ) : Fin d→ℝ := ∑ j : Fin (d+1), coeff j • vertex j

theorem coeff_pos {d : ℕ} (i : Fin (d+1)) : 0<coeff i := by unfold coeff; positivity
theorem coeff_sum (d : ℕ) : ∑ i : Fin (d+1), coeff i=1 := by
  simp [coeff]
  field_simp
theorem middle_mem (d : ℕ) : middle d∈D d :=
  (D_convex d).sum_mem (fun i _=>(coeff_pos i).le) (coeff_sum d) (fun i _=>vertex_mem i)
theorem bary_middle (d : ℕ) (j : Fin (d+1)) : bary (middle d) j=coeff j := by
  unfold middle
  rw [bary_affine _ _ (coeff_sum d)]
  simp [bary_vertex,mul_ite,mul_one,mul_zero,eq_comm]
theorem X_middle_pos (d : ℕ) : 0<X (middle d) := by
  unfold X
  exact prod_pos (fun i _=>by rw [bary_middle]; exact coeff_pos i)
theorem Y_vertex_mix_zero (d : ℕ) : ∑ i : Fin (d+1), coeff i*Y (vertex i)=0 := by simp [Y_vertex]

def baryPoly {d : ℕ} : Fin (d+1)→MvPolynomial (Fin d) ℝ :=
  Fin.cons (1-∑ i,MvPolynomial.X i) MvPolynomial.X
def Xpoly (d : ℕ) : MvPolynomial (Fin d) ℝ := ∏ j,baryPoly j
def Ypoly (d : ℕ) : MvPolynomial (Fin d) ℝ := 1-∑ j,(baryPoly j)^2

theorem eval_baryPoly {d : ℕ} (x : Fin d→ℝ) (j : Fin (d+1)) :
    MvPolynomial.eval x (baryPoly j)=bary x j := by
  refine Fin.cases ?_ (fun i=>?_) j <;> simp [baryPoly,bary,map_sum]
theorem eval_Xpoly {d : ℕ} (x : Fin d→ℝ) : MvPolynomial.eval x (Xpoly d)=X x := by
  simp [Xpoly,X,map_prod,eval_baryPoly]
theorem eval_Ypoly {d : ℕ} (x : Fin d→ℝ) : MvPolynomial.eval x (Ypoly d)=Y x := by
  simp [Ypoly,Y,map_sum,eval_baryPoly]

theorem finite_test {d n : ℕ} (hn : n≤d) (t : Fin n→(Fin d→ℝ)) (a : Fin n→ℝ)
    (ht : ∀ i,t i∈D d) (ha : ∀ i,0≤a i) (hs : ∑ i,a i=1) :
    X (∑ i,a i • t i)≤∑ i,a i*Y (t i) := by
  classical
  have H (i : Fin n) : ∃ k : Fin (d+1), ∀ j,bary (t i) j≤bary (t i) k := by
    obtain ⟨k,_,hk⟩ := exists_max_image univ (bary (t i)) (univ_nonempty)
    exact ⟨k,fun j=>hk j (mem_univ _)⟩
  choose k hk using H
  have hns : ¬ Function.Surjective k := by
    intro h
    have H := Fintype.card_le_of_surjective k h
    simp at H
    omega
  unfold Function.Surjective at hns
  push Not at hns
  obtain ⟨l,hl⟩ := hns
  have hc : (∑ i,a i • t i)∈D d := (D_convex d).sum_mem (fun i _=>ha i) hs (fun i _=>ht i)
  calc
    _ ≤ bary (∑ i,a i • t i) l := X_le_bary hc l
    _ = ∑ i,a i*bary (t i) l := bary_affine t a hs l
    _ ≤ _ := sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left
      (Y_ge_omitted (ht i) (hk i) (Ne.symm (hl i))) (ha i))

end Simplex
end StochSep

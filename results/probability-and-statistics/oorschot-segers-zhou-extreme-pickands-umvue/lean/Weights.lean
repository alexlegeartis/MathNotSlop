import Sums
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Finset
open scoped BigOperators
namespace Pickands

/-- Cumulative sums of an arbitrary set of spacings, indices 0,…,n−1. -/
def cumulative {n:ℕ} (D:Sample n) (i:Fin n):ℝ :=
  ∑ r:Fin n,if r≤i then D r else 0

lemma cumulative_diff {n:ℕ} (D:Sample n) {i j:Fin n} (hij:i≤j):
    cumulative D j-cumulative D i = ∑ r:Fin n,if i<r ∧ r≤j then D r else 0:=by
  unfold cumulative
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hi:r≤i
  · have hj:=hi.trans hij
    simp [hi,hj,not_lt.mpr hi]
  · have hi':i<r:=lt_of_not_ge hi
    by_cases hj:r≤j <;> simp [hi,hi',hj]

lemma pair_cum_point {n:ℕ} (D:Sample n) (i j:Fin n):
    (if i<j then cumulative D j-cumulative D i else 0)=
      ∑ r:Fin n,if i<r ∧ r≤j then D r else 0:=by
  by_cases h:i<j
  · rw [if_pos h,cumulative_diff D h.le]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro r hr
    have hh:¬(i<r ∧ r≤j):=fun h' => h (h'.1.trans_le h'.2)
    simp [hh]

lemma triple_cum_point {n:ℕ} (D:Sample n) (i j k:Fin n):
    (if i<j ∧ j<k then cumulative D k-cumulative D j else 0)=
      ∑ r:Fin n,if i<j ∧ j<r ∧ r≤k then D r else 0:=by
  by_cases h:i<j ∧ j<k
  · rw [if_pos h,cumulative_diff D h.2.le]
    simp [h.1]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro r hr
    have hh:¬(i<j ∧ j<r ∧ r≤k):=fun h' => h ⟨h'.1,h'.2.1.trans_le h'.2.2⟩
    simp [hh]

/-- Exact pair multiplicity r(n−r) of spacing r. -/
theorem pair_spacing_weights {n:ℕ} (D:Sample n):
    pairSum n (fun i j=>cumulative D j-cumulative D i)=
      ∑ r:Fin n,(r.val:ℝ)*((n:ℝ)-(r.val:ℝ))*D r:=by
  unfold pairSum
  simp_rw [pair_cum_point]
  calc
    _ = ∑ i:Fin n,∑ r:Fin n,∑ j:Fin n,if i<r ∧ r≤j then D r else 0:=by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ r:Fin n,∑ i:Fin n,∑ j:Fin n,if i<r ∧ r≤j then D r else 0:=by rw [Finset.sum_comm]
    _ = _:=by
      apply Finset.sum_congr rfl
      intro r hr
      have he (i:Fin n): (∑ j:Fin n,if i<r ∧ r≤j then D r else 0)=
        if i<r then ((n:ℝ)-(r.val:ℝ))*D r else 0:=by
        by_cases hir:i<r
        · simp only [hir,true_and,if_true]; exact sum_ge_const r (D r)
        · simp [hir]
      simp_rw [he,sum_lt_const]
      ring

/-- Exact top-two triple multiplicity choose(r,2)(n−r). -/
theorem triple_spacing_weights {n:ℕ} (D:Sample n):
    tripleSum n (fun _ j k=>cumulative D k-cumulative D j)=
      ∑ r:Fin n,(r.val.choose 2:ℝ)*((n:ℝ)-(r.val:ℝ))*D r:=by
  unfold tripleSum
  simp_rw [triple_cum_point]
  calc
    _ = ∑ i:Fin n,∑ j:Fin n,∑ r:Fin n,∑ k:Fin n,if i<j ∧ j<r ∧ r≤k then D r else 0:=by
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj; rw [Finset.sum_comm]
    _ = ∑ i:Fin n,∑ r:Fin n,∑ j:Fin n,∑ k:Fin n,if i<j ∧ j<r ∧ r≤k then D r else 0:=by
      apply Finset.sum_congr rfl; intro i hi; rw [Finset.sum_comm]
    _ = ∑ r:Fin n,∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,if i<j ∧ j<r ∧ r≤k then D r else 0:=by rw [Finset.sum_comm]
    _ = ∑ r:Fin n,∑ j:Fin n,∑ i:Fin n,∑ k:Fin n,if i<j ∧ j<r ∧ r≤k then D r else 0:=by
      apply Finset.sum_congr rfl; intro r hr; rw [Finset.sum_comm]
    _ = _:=by
      apply Finset.sum_congr rfl
      intro r hr
      have he (j:Fin n) (i:Fin n):
        (∑ k:Fin n,if i<j ∧ j<r ∧ r≤k then D r else 0)=
          if i<j ∧ j<r then ((n:ℝ)-(r.val:ℝ))*D r else 0:=by
        by_cases hir:i<j ∧ j<r
        · simp only [hir.1,hir.2,true_and,if_true]; exact sum_ge_const r (D r)
        · have hfalse (k:Fin n):¬(i<j ∧ j<r ∧ r≤k):=fun h=>hir ⟨h.1,h.2.1⟩
          simp [hir,hfalse]
      simp_rw [he]
      have hinner (j:Fin n):
        (∑ i:Fin n,if i<j ∧ j<r then ((n:ℝ)-(r.val:ℝ))*D r else 0)=
        if j<r then (j.val:ℝ)*(((n:ℝ)-(r.val:ℝ))*D r) else 0:=by
        by_cases hjr:j<r
        · simp only [hjr,and_true,if_true]; exact sum_lt_const j _
        · simp [hjr]
      simp_rw [hinner]
      rw [sum_lt_fin r (fun j:ℕ=>(j:ℝ)*(((n:ℝ)-(r.val:ℝ))*D r)),←Finset.sum_mul,
        ←sum_choose_col r.val 1]
      simp [Nat.choose_one_right,mul_assoc]

def den {n:ℕ} (r:Fin n):ℝ:=(n:ℝ)-(r.val:ℝ)
lemma den_pos {n:ℕ} (r:Fin n):0<den r:=by
  unfold den
  exact sub_pos.mpr (by exact_mod_cast r.isLt)

def normCumulative {n:ℕ} (F:Sample n):Sample n:=cumulative (fun r=>F r/den r)
def pairWeight {n:ℕ} (r:Fin n):ℝ:=(r.val:ℝ)/(n.choose 2:ℝ)
def tripleWeight {n:ℕ} (r:Fin n):ℝ:=(r.val.choose 2:ℝ)/(n.choose 3:ℝ)

theorem pair_normalized_weights {n:ℕ} (F:Sample n):
    pairSum n (fun i j=>normCumulative F j-normCumulative F i)/(n.choose 2:ℝ)=
      ∑ r:Fin n,pairWeight r*F r:=by
  rw [normCumulative,pair_spacing_weights,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  unfold pairWeight den
  have h: (n:ℝ)-(r.val:ℝ)≠0:=(den_pos r).ne'
  by_cases hc:(n.choose 2:ℝ)=0
  · simp [hc]
  · field_simp [h,hc] <;> ring

theorem triple_normalized_weights {n:ℕ} (F:Sample n):
    tripleSum n (fun _ j k=>normCumulative F k-normCumulative F j)/(n.choose 3:ℝ)=
      ∑ r:Fin n,tripleWeight r*F r:=by
  rw [normCumulative,triple_spacing_weights,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  unfold tripleWeight den
  have h: (n:ℝ)-(r.val:ℝ)≠0:=(den_pos r).ne'
  by_cases hc:(n.choose 3:ℝ)=0
  · simp [hc]
  · field_simp [h,hc] <;> ring

lemma choose2_real (n:ℕ): (n.choose 2:ℝ)=(n:ℝ)*((n:ℝ)-1)/2:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.cast_add,Nat.choose_one_right,ih,Nat.cast_succ]
    ring

lemma choose3_real (n:ℕ): (n.choose 3:ℝ)=(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)/6:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.cast_add,choose2_real,ih,Nat.cast_succ]
    ring

lemma choose2_pos {n:ℕ} (hn:3≤n):0<(n.choose 2:ℝ):=by
  rw [choose2_real]
  have h:3≤(n:ℝ):=by exact_mod_cast hn
  have h0:0<(n:ℝ):=by linarith
  have h1:0<(n:ℝ)-1:=by linarith
  have h2:0<(n:ℝ)-2:=by linarith
  positivity

lemma choose3_pos {n:ℕ} (hn:3≤n):0<(n.choose 3:ℝ):=by
  rw [choose3_real]
  have h:3≤(n:ℝ):=by exact_mod_cast hn
  have h0:0<(n:ℝ):=by linarith
  have h1:0<(n:ℝ)-1:=by linarith
  have h2:0<(n:ℝ)-2:=by linarith
  positivity

lemma sum_sq (n:ℕ):
    (∑ r∈Finset.range n,(r:ℝ)^2)=(n:ℝ)*((n:ℝ)-1)*(2*(n:ℝ)-1)/6:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

lemma sum_choose2_sq (n:ℕ):
    (∑ r∈Finset.range n,(r.choose 2:ℝ)^2)=
      (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*(3*(n:ℝ)^2-6*(n:ℝ)+1)/60:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,choose2_real,Nat.cast_succ]
    ring

theorem pair_variance_formula {n:ℕ} (hn:3≤n):
    (∑ r:Fin n,(pairWeight r)^2)=2*(2*(n:ℝ)-1)/(3*(n:ℝ)*((n:ℝ)-1)):=by
  unfold pairWeight
  simp_rw [div_pow,←Finset.sum_div]
  rw [sum_fin_nat n (fun r:ℕ=>(r:ℝ)^2),sum_sq,choose2_real]
  have h:3≤(n:ℝ):=by exact_mod_cast hn
  have h0:(n:ℝ)≠0:=by linarith
  have h1:(n:ℝ)-1≠0:=by linarith
  field_simp [h0,h1] <;> ring

theorem triple_variance_formula {n:ℕ} (hn:3≤n):
    (∑ r:Fin n,(tripleWeight r)^2)=
      3*(3*(n:ℝ)^2-6*(n:ℝ)+1)/(5*(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)):=by
  unfold tripleWeight
  simp_rw [div_pow,←Finset.sum_div]
  rw [sum_fin_nat n (fun r:ℕ=>(r.choose 2:ℝ)^2),sum_choose2_sq,choose3_real]
  have h:3≤(n:ℝ):=by exact_mod_cast hn
  have h0:(n:ℝ)≠0:=by linarith
  have h1:(n:ℝ)-1≠0:=by linarith
  have h2:(n:ℝ)-2≠0:=by linarith
  field_simp [h0,h1,h2] <;> ring

def gapConst (n:ℕ):ℝ:=((n:ℝ)+1)*(7*(n:ℝ)-11)/(15*(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2))

theorem gap_formula {n:ℕ} (hn:3≤n):
    (∑ r:Fin n,(tripleWeight r)^2)-(∑ r:Fin n,(pairWeight r)^2)=gapConst n:=by
  rw [pair_variance_formula hn,triple_variance_formula hn,gapConst]
  have h:3≤(n:ℝ):=by exact_mod_cast hn
  have h0:(n:ℝ)≠0:=by linarith
  have h1:(n:ℝ)-1≠0:=by linarith
  have h2:(n:ℝ)-2≠0:=by linarith
  field_simp [h0,h1,h2] <;> ring

theorem gap_pos {n:ℕ} (hn:3≤n):0<gapConst n:=by
  unfold gapConst
  have h:3≤(n:ℝ):=by exact_mod_cast hn
  have h0:0<(n:ℝ):=by linarith
  have h1:0<(n:ℝ)-1:=by linarith
  have h2:0<(n:ℝ)-2:=by linarith
  have h3:0<7*(n:ℝ)-11:=by linarith
  have h4:0<(n:ℝ)+1:=by linarith
  positivity

#print axioms pair_spacing_weights
#print axioms triple_spacing_weights
#print axioms pair_variance_formula
#print axioms triple_variance_formula
#print axioms gap_formula
#print axioms gap_pos
end Pickands

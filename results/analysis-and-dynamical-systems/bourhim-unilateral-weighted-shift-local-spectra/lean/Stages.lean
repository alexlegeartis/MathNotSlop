import AnalyticInput
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Set Filter Finset Polynomial
open scoped ENNReal NNReal Topology
namespace Bourhim
noncomputable section

def center : ℂ := 1/2
def delta : ℝ := (2:ℝ)⁻¹^20
def U : Set ℂ := Metric.ball center delta
def K : Set ℂ := Metric.closedBall center delta

structure Stage where
  m : ℕ
  p : ℂ[X]
  deg : p.natDegree≤m

structure Correction (s : Stage) where
  D : ℕ
  Q : ℂ[X]
  large : 4*(s.m+1)≤D
  deg : Q.natDegree≤D
  preserve : ∀ i≤s.m,Q.coeff i=s.p.coeff i
  coeff_bound : ∀ i,‖Q.coeff i‖≤Real.exp (3*(D:ℝ))
  small : ∀ z∈K,‖Q.eval z‖≤Real.exp (-8*(D:ℝ))

def nextStage (s : Stage) (b : Correction s) : Stage :=
  ⟨2*b.D,b.Q,b.deg.trans (by omega)⟩

namespace Iteration
variable (F : ∀ s : Stage, Correction s)
def stage : ℕ→Stage
  | 0 => ⟨0,1,by simp⟩
  | j+1 => nextStage (stage j) (F (stage j))
def m (j : ℕ) := (stage F j).m
def D (j : ℕ) := (F (stage F j)).D
def P (j : ℕ) := (stage F j).p
def Q (j : ℕ) := (F (stage F j)).Q
@[simp] lemma m_zero : m F 0=0 := rfl
@[simp] lemma P_zero : P F 0=1 := rfl
lemma m_succ (j : ℕ) : m F (j+1)=2*D F j := rfl
lemma P_succ (j : ℕ) : P F (j+1)=Q F j := rfl
lemma D_large (j : ℕ) : 4*(m F j+1)≤D F j := (F (stage F j)).large
lemma m_strict : StrictMono (m F) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [m_succ]
  have := D_large F j
  omega
lemma m_ge (j : ℕ) : j≤m F j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := m_strict F (Nat.lt_succ_self j)
    change j+1≤m F (j+1)
    change m F j<m F (j+1) at h
    omega
lemma m_unbounded (n : ℕ) : ∃ j,n≤m F (j+1) :=
  ⟨n,(Nat.le_succ n).trans (m_ge F (n+1))⟩

def idx (n : ℕ) : ℕ := Nat.find (m_unbounded F n)
lemma idx_right (n : ℕ) : n≤m F (idx F n+1) := Nat.find_spec (m_unbounded F n)
lemma idx_left {n : ℕ} (hn : 0<n) : m F (idx F n)<n := by
  generalize he : idx F n=j
  cases j with
  | zero => simpa
  | succ j =>
    by_contra! h
    have hh := Nat.find_min' (m_unbounded F n) h
    change idx F n≤j at hh
    omega
lemma idx_of {j n : ℕ} (hl : m F j<n) (hr : n≤m F (j+1)) :
    idx F n=j := by
  have hn : 0<n := Nat.zero_lt_of_lt hl
  have h1 := Nat.find_min' (m_unbounded F n) hr
  change idx F n≤j at h1
  apply le_antisymm h1
  by_contra! h
  have H := m_strict F |>.monotone (show idx F n+1≤j by omega)
  exact (not_lt_of_ge ((idx_right F n).trans H)) hl

def c (n : ℕ) : ℂ := if n=0 then 1 else (Q F (idx F n)).coeff n
def beta (n : ℕ) : ℝ :=
  if n=0 then 1 else
    let j := idx F n
    if n≤D F j then Real.exp (-8*(D F j:ℝ))
    else Real.exp (-8*(2*(D F j:ℝ)-n))
@[simp] lemma c_zero : c F 0=1 := by simp [c]
@[simp] lemma beta_zero : beta F 0=1 := by simp [beta]
lemma c_block {n j : ℕ} (hl : m F j<n) (hr : n≤m F (j+1)) :
    c F n=(Q F j).coeff n := by
  simp [c,(Nat.zero_lt_of_lt hl).ne',idx_of F hl hr]
lemma beta_block {n j : ℕ} (hl : m F j<n) (hr : n≤m F (j+1)) :
    beta F n = if n≤D F j then Real.exp (-8*(D F j:ℝ))
      else Real.exp (-8*(2*(D F j:ℝ)-n)) := by
  simp [beta,(Nat.zero_lt_of_lt hl).ne',idx_of F hl hr]
lemma beta_pos (n : ℕ) : 0<beta F n := by
  simp only [beta]
  split_ifs <;> positivity
lemma beta_le_one (n : ℕ) : beta F n≤1 := by
  by_cases hn : n=0
  · simp [hn]
  · have hl := idx_left F (Nat.pos_of_ne_zero hn)
    have hr := idx_right F n
    rw [beta_block F hl hr]
    rw [m_succ] at hr
    split
    · exact Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (D F (idx F n))])
    · apply Real.exp_le_one_iff.mpr
      have hh : (n:ℝ)≤2*(D F (idx F n):ℝ) := by exact_mod_cast hr
      linarith
lemma beta_peak (j : ℕ) : beta F (m F j)=1 := by
  cases j with
  | zero => simp
  | succ j =>
    rw [beta_block F (m_strict F (Nat.lt_succ_self j)) le_rfl]
    rw [m_succ,if_neg (by have := D_large F j; omega)]
    push_cast
    simp

lemma preserve (j : ℕ) : ∀ i≤m F j,c F i=(P F j).coeff i := by
  induction j with
  | zero =>
    intro i hi
    have : i=0 := by simpa using hi
    simp [this]
  | succ j ih =>
    intro i hi
    by_cases h : i≤m F j
    · rw [ih i h,P_succ]
      exact ((F (stage F j)).preserve i h).symm
    · exact c_block F (by omega) hi

lemma coeff_Q {j : ℕ} {n i : ℕ} (hn : n≤m F (j+1)) (hi : i≤n) :
    c F i=(Q F j).coeff i := by
  rw [preserve F (j+1) i (hi.trans hn),P_succ]

lemma ratio_bound (n : ℕ) : beta F (n+1)≤Real.exp 8*beta F n := by
  let j := idx F (n+1)
  have hl : m F j<n+1 := idx_left F (Nat.succ_pos n)
  have hr : n+1≤m F (j+1) := idx_right F (n+1)
  rw [beta_block F hl hr]
  by_cases hn : n=m F j
  · rw [hn,beta_peak]
    have hd := D_large F j
    rw [if_pos (by omega),mul_one]
    exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (D F j)])
  have hn' : m F j<n := by omega
  rw [beta_block F hn' (by omega)]
  by_cases hD : n+1≤D F j
  · rw [if_pos hD,if_pos (by omega)]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by norm_num))
  · rw [if_neg hD]
    by_cases hnD : n≤D F j
    · have hEq : n=D F j := by omega
      rw [if_pos hnD,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      rw [hEq]
      ring_nf
      exact le_rfl
    · rw [if_neg hnD,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      ring_nf
      exact le_rfl

lemma recovery_ratio {j n : ℕ} (hn : D F j<n) (hn' : n≤2*D F j) :
    beta F n=Real.exp (-8*(2*(D F j:ℝ)-n)) := by
  rw [beta_block F (j := j) (by have := D_large F j; omega) (by rwa [m_succ]),if_neg (by omega)]

lemma recovery_start (j : ℕ) : beta F (D F j)=Real.exp (-8*(D F j:ℝ)) := by
  rw [beta_block F (j := j) (by have := D_large F j; omega) (by rw [m_succ]; omega),if_pos le_rfl]

def weights : Weights where
  w n := beta F (n+1)/beta F n
  pos n := div_pos (beta_pos F _) (beta_pos F _)
  M := Real.exp 8
  bound n := (div_le_iff₀ (beta_pos F _)).mpr (by simpa only [mul_comm] using ratio_bound F n)
lemma weights_beta (n : ℕ) : (weights F).beta n=beta F n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Weights.beta_succ,ih]
    change beta F n*(beta F (n+1)/beta F n)=_
    field_simp [(beta_pos F n).ne']

end Iteration
end
end Bourhim

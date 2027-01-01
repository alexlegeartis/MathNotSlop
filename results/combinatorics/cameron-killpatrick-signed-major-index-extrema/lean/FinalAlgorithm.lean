import CoeffBounds
namespace SignedExtrema
open scoped BigOperators
open Polynomial
noncomputable section
attribute [local instance] Classical.propDecidable

def factor {R : Type*} [CommRing R] (q : R) (i : ℕ) : R[X] :=
  1-C (q^i)*X

def factors (n : ℕ) : List (Fin (n+1)) :=
  (Finset.univ : Finset (Fin (n+1))).toList

theorem factors_length (n : ℕ) : (factors n).length=n+1 := by simp [factors]

def runFactors {R : Type*} [CommRing R] (n : ℕ) (q : R)
    (l : List (Fin (n+1))) (p : R[X]) : R[X] :=
  l.foldl (fun p i => stepFactor n q p i.val) p

theorem run_agree {R : Type*} [CommRing R] (n : ℕ) (q : R)
    (l : List (Fin (n+1))) (p : R[X]) :
    agree n (runFactors n q l p) (p*(l.map (fun i => factor q i.val)).prod) := by
  induction l generalizing p with
  | nil =>
    simp [runFactors,agree]
  | cons i l ih =>
    intro m hm
    simp only [runFactors,List.foldl_cons,List.map_cons,List.prod_cons]
    change (runFactors n q l (stepFactor n q p i.val)).coeff m =
      (p*(factor q i.val*(l.map fun j => factor q j.val).prod)).coeff m
    calc
      _ = (stepFactor n q p i.val*(l.map fun j => factor q j.val).prod).coeff m :=
        ih _ m hm
      _ = ((p*factor q i.val)*(l.map fun j => factor q j.val).prod).coeff m :=
        agree_mul n (clip_agree n _) (agree_refl n _) m hm
      _ = _ := by rw [mul_assoc]

theorem factor_prod {R : Type*} [CommRing R] (n : ℕ) (q : R) :
    ((factors n).map (fun i => factor q i.val)).prod = denominator n q := by
  unfold factors denominator factor
  simpa only [Finset.toList_toFinset] using
    (List.prod_toFinset (fun i : Fin (n+1) => 1-C (q^i.val)*X)
      (Finset.nodup_toList (Finset.univ : Finset (Fin (n+1))))).symm

/-- The actual finite algorithm, clip after every factor (and once at the end). -/
def recover {R : Type*} [CommRing R] (S : Finset Pattern) (n : ℕ) (q : R) : R[X] :=
  clip n (runFactors n q (factors n) (boundedA S n n q))

theorem recover_eq_joint {R : Type*} [CommRing R] (S : Finset Pattern) (n : ℕ) (q : R) :
    recover S n q = J S n q := by
  ext m
  unfold recover
  rw [clip_coeff]
  by_cases hm : m≤n
  · rw [if_pos hm,run_agree n q _ _ m hm,factor_prod,mul_comm]
    exact joint_recovery S n q hm
  · rw [if_neg hm,J_support S n q (by omega)]

theorem recover_eq_major (S : Finset Pattern) (n : ℕ) :
    Polynomial.eval 1 (recover S n (X : ℤ[X])) =
      ∑ w : Word n, if wordAvoids S w then (X : ℤ[X])^major w else 0 := by
  rw [recover_eq_joint,J_major_eval]

theorem clip_tri {n : ℕ} (p : BiPoly) (hp : triSupport n p) : triSupport n (clip n p) := by
  intro u v huv
  rw [clip_coeff]
  split
  · exact hp u v huv
  · simp

theorem clip_magnitude {n : ℕ} (p : BiPoly) (B : ℤ) (hB : 0≤B)
    (hp : magnitudeBound p B) : magnitudeBound (clip n p) B := by
  intro u v
  rw [clip_coeff]
  split
  · exact hp u v
  · simp; omega

theorem run_tri (n : ℕ) (l : List (Fin (n+1))) (p : BiPoly) (hp : triSupport n p) :
    triSupport n (runFactors n (X : ℤ[X]) l p) := by
  induction l generalizing p with
  | nil => exact hp
  | cons i l ih =>
    exact ih _ (step_tri p hp i.val (Nat.le_of_lt_succ i.isLt))

theorem run_magnitude (n : ℕ) (l : List (Fin (n+1))) (p : BiPoly) (B : ℤ)
    (hB : 0≤B) (hp : magnitudeBound p B) :
    magnitudeBound (runFactors n (X : ℤ[X]) l p) (2^l.length*B) := by
  induction l generalizing p B with
  | nil => simpa [runFactors] using hp
  | cons i l ih =>
    have H := ih (stepFactor n (X : ℤ[X]) p i.val) (2*B) (by omega)
      (step_magnitude p B hB hp i.val)
    change magnitudeBound (runFactors n (X : ℤ[X]) l (stepFactor n (X : ℤ[X]) p i.val))
      (2^(l.length+1)*B)
    rw [pow_succ,mul_assoc]
    exact H

theorem recover_tri (S : Finset Pattern) (n : ℕ) :
    triSupport n (recover S n (X : ℤ[X])) :=
  clip_tri _ (run_tri n _ _ (boundedA_tri S n))

def initialMagnitude (n : ℕ) : ℕ := (2*(n+1))^n
def finalMagnitude (n : ℕ) : ℕ := 2^(n+1) * initialMagnitude n

theorem recover_magnitude (S : Finset Pattern) (n : ℕ) :
    magnitudeBound (recover S n (X : ℤ[X])) (finalMagnitude n : ℤ) := by
  unfold recover
  apply clip_magnitude
  · positivity
  · have h := run_magnitude n (factors n) (boundedA S n n (X : ℤ[X]))
      (initialMagnitude n : ℤ) (by positivity) (boundedA_magnitude S n)
    rw [factors_length] at h
    simpa [finalMagnitude] using h

/-- The stated bit bound for all coefficients after ≤ n+1 factors. -/
theorem factor_magnitude_le_final (S : Finset Pattern) (n : ℕ)
    (l : List (Fin (n+1))) (hl : l.length≤n+1) :
    magnitudeBound (runFactors n (X : ℤ[X]) l (boundedA S n n (X : ℤ[X])))
      (finalMagnitude n : ℤ) := by
  have h := run_magnitude n l (boundedA S n n (X : ℤ[X]))
    (initialMagnitude n : ℤ) (by positivity) (boundedA_magnitude S n)
  intro u v
  have h₁ := h u v
  have hn : 2^l.length * initialMagnitude n ≤ finalMagnitude n := by
    unfold finalMagnitude
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl)
  have H : ((2^l.length * initialMagnitude n : ℕ) : ℤ) ≤ (finalMagnitude n : ℤ) := by exact_mod_cast hn
  push_cast at H
  constructor <;> linarith

theorem finalMagnitude_binary (n : ℕ) :
    (finalMagnitude n).log2 + 1 ≤ n+2+n*((n+1).log2+2) := by
  have hpos : finalMagnitude n ≠ 0 := by unfold finalMagnitude initialMagnitude; positivity
  apply Nat.succ_le_of_lt
  apply (Nat.log2_lt hpos).mpr
  have h : 2*(n+1) ≤ 2^((n+1).log2+2) := by
    rw [pow_succ]
    have hh := Nat.lt_log2_self (n := n+1)
    omega
  have hp := Nat.pow_le_pow_left h n
  unfold finalMagnitude initialMagnitude
  calc
    _ ≤ 2^(n+1) * (2^((n+1).log2+2))^n :=
      Nat.mul_le_mul_left _ hp
    _ = 2^(n+1+n*((n+1).log2+2)) := by
      rw [← pow_mul,← pow_add]
      congr 1
      ring
    _ < 2^(n+2+n*((n+1).log2+2)) := by
      exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- Include terminal summation of each completed table and evaluation at u=1. -/
def terminalWork (S : Finset Pattern) (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n+1), Fintype.card (State S m)*(n*m+1)

def evalWork (n : ℕ) : ℕ := (n+1)*(n*n+1)

theorem terminalWork_bound (S : Finset Pattern) (n : ℕ) (hS : S.card≤2) :
    terminalWork S n ≤ 4*(n+1)^5 := by
  unfold terminalWork
  calc
    _ ≤ ∑ _ ∈ Finset.range (n+1), 4*(n+1)^4 := by
      apply Finset.sum_le_sum
      intro m hm
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      calc
        _ ≤ (4*(n+1)^2)*(n+1)^2 :=
          Nat.mul_le_mul (state_bound_two S h hS) (degreeGrid n m h)
        _ = _ := by ring
    _ = _ := by simp; ring

theorem evalWork_bound (n : ℕ) : evalWork n ≤ (n+1)^3 := by
  unfold evalWork
  calc
    _ ≤ (n+1)*(n+1)^2 := Nat.mul_le_mul_left _ (degreeGrid n n le_rfl)
    _ = _ := by ring

theorem all_operations_bound (S : Finset Pattern) (n : ℕ) (hS : S.card≤2) :
    seriesWork S n+terminalWork S n+denominatorWork n+evalWork n ≤ 14*(n+1)^7 := by
  have h1 := seriesWork_bound S n hS
  have h2 := terminalWork_bound S n hS
  have h3 := denominatorWork_bound n
  have h4 := evalWork_bound n
  have h5 : (n+1)^5≤(n+1)^7 := Nat.pow_le_pow_right (by omega) (by omega)
  have h6 : (n+1)^4≤(n+1)^7 := Nat.pow_le_pow_right (by omega) (by omega)
  have h7 : (n+1)^3≤(n+1)^7 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

#print axioms recover_eq_joint
#print axioms recover_eq_major
#print axioms recover_tri
#print axioms factor_magnitude_le_final
#print axioms finalMagnitude_binary
#print axioms all_operations_bound
end
end SignedExtrema

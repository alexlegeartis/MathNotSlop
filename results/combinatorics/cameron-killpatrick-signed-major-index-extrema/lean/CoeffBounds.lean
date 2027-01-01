import PolynomialRecovery
import Scatter
namespace SignedExtrema
open scoped BigOperators
open Polynomial
noncomputable section
attribute [local instance] Classical.propDecidable

theorem history_card (m n : ℕ) : Fintype.card (History m n) = (2*(m+1))^n := by
  simp [History]

theorem monomial_sum_coeff_bounds {A : Type*} [Fintype A] (p : A→Prop)
    [DecidablePred p] (wt : A→ℕ) (k : ℕ) :
    let c := (∑ a : A, if p a then (X : ℤ[X])^wt a else 0).coeff k
    0 ≤ c ∧ c ≤ (Fintype.card A : ℤ) := by
  dsimp
  rw [Polynomial.finsetSum_coeff]
  have H (a : A) : 0 ≤ (if p a then (X : ℤ[X])^wt a else 0).coeff k ∧
      (if p a then (X : ℤ[X])^wt a else 0).coeff k ≤ 1 := by
    by_cases h : p a
    · rw [if_pos h,coeff_X_pow]
      split <;> omega
    · simp [h]
  constructor
  · exact Finset.sum_nonneg (fun a _ => (H a).1)
  · calc
      _ ≤ ∑ _ : A, (1 : ℤ) := Finset.sum_le_sum fun a _ => (H a).2
      _ = _ := by simp

theorem monomial_sum_coeff_zero {A : Type*} [Fintype A] (p : A→Prop)
    [DecidablePred p] (wt : A→ℕ) (k : ℕ) (H : ∀ a, wt a < k) :
    (∑ a : A, if p a then (X : ℤ[X])^wt a else 0).coeff k = 0 := by
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro a ha
  by_cases h : p a
  · rw [if_pos h,coeff_X_pow,if_neg (Nat.ne_of_gt (H a))]
  · simp [h]

theorem table_coeff_bounds (S : Finset Pattern) (m n : ℕ) (t : State S m) (k : ℕ) :
    let c := (table S m (X : ℤ[X]) n t).coeff k
    0 ≤ c ∧ c ≤ ((2*(m+1))^n : ℕ) := by
  dsimp
  rw [table_eq,exactTable]
  simpa only [history_card,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using
    monomial_sum_coeff_bounds (fun h : History m n => good S (List.ofFn h) ∧ stateOf S (List.ofFn h)=t)
      historyWeight k

theorem table_coeff_zero (S : Finset Pattern) (m n : ℕ) (t : State S m) {k : ℕ}
    (hk : n*m<k) : (table S m (X : ℤ[X]) n t).coeff k=0 := by
  rw [table_eq,exactTable]
  exact monomial_sum_coeff_zero _ _ k (fun h => (historyWeight_le h).trans_lt hk)

theorem A_coeff_bounds (S : Finset Pattern) (m n k : ℕ) :
    let c := (A S m n (X : ℤ[X])).coeff k
    0 ≤ c ∧ c ≤ ((2*(m+1))^n : ℕ) := by
  dsimp
  rw [A_exact]
  simpa only [history_card,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using
    monomial_sum_coeff_bounds (fun h : History m n => good S (List.ofFn h)) historyWeight k

theorem A_coeff_zero (S : Finset Pattern) (m n : ℕ) {k : ℕ} (hk : n*m<k) :
    (A S m n (X : ℤ[X])).coeff k=0 := by
  rw [A_exact]
  exact monomial_sum_coeff_zero _ _ k (fun h => (historyWeight_le h).trans_lt hk)

theorem coeff_boundedA_outside {R : Type*} [CommSemiring R] (S : Finset Pattern)
    (n : ℕ) {L m : ℕ} (hm : L<m) (q : R) :
    (boundedA S n L q).coeff m=0 := by
  unfold boundedA
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k hk
  rw [coeff_C_mul_X_pow,if_neg (by have h := Finset.mem_range.mp hk; omega)]

def clip {R : Type*} [Semiring R] (n : ℕ) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (n+1), C (p.coeff k)*X^k

theorem clip_coeff {R : Type*} [Semiring R] (n : ℕ) (p : R[X]) (k : ℕ) :
    (clip n p).coeff k = if k≤n then p.coeff k else 0 := by
  unfold clip
  rw [Polynomial.finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  simp [Nat.lt_succ_iff]

theorem clip_agree {R : Type*} [Semiring R] (n : ℕ) (p : R[X]) :
    agree n (clip n p) p := by
  intro k hk
  rw [clip_coeff,if_pos hk]

abbrev BiPoly := Polynomial (Polynomial ℤ)

/-- Through denominator multiplication the retained bidegree lies in q-degree ≤ n*u-degree. -/
def triSupport (n : ℕ) (p : BiPoly) : Prop :=
  ∀ u v : ℕ, n*u < v → (p.coeff u).coeff v=0

def magnitudeBound (p : BiPoly) (B : ℤ) : Prop :=
  ∀ u v : ℕ, -B ≤ (p.coeff u).coeff v ∧ (p.coeff u).coeff v ≤ B

theorem boundedA_tri (S : Finset Pattern) (n : ℕ) :
    triSupport n (boundedA S n n (X : ℤ[X])) := by
  intro u v hv
  by_cases hu : u≤n
  · rw [coeff_boundedA S n hu]
    exact A_coeff_zero S u n hv
  · rw [coeff_boundedA_outside S n (by omega)]
    simp

theorem boundedA_magnitude (S : Finset Pattern) (n : ℕ) :
    magnitudeBound (boundedA S n n (X : ℤ[X])) ((2*(n+1))^n : ℕ) := by
  intro u v
  by_cases hu : u≤n
  · rw [coeff_boundedA S n hu]
    have h := A_coeff_bounds S u n v
    have H : (2*(u+1))^n ≤ (2*(n+1))^n := Nat.pow_le_pow_left (by omega) _
    have HZ : ((2*(u+1))^n : ℕ) ≤ (((2*(n+1))^n : ℕ) : ℤ) := by exact_mod_cast H
    constructor <;> omega
  · rw [coeff_boundedA_outside S n (by omega)]
    simp
    positivity

theorem shift_coeff_zero (p : BiPoly) (i v : ℕ) :
    ((p*(C ((X : ℤ[X])^i)*X)).coeff 0).coeff v=0 := by
  rw [← mul_assoc,coeff_mul_X_zero,coeff_zero]

theorem shift_coeff_succ (p : BiPoly) (i u v : ℕ) :
    ((p*(C ((X : ℤ[X])^i)*X)).coeff (u+1)).coeff v =
      if i≤v then (p.coeff u).coeff (v-i) else 0 := by
  rw [← mul_assoc,coeff_mul_X,coeff_mul_C,coeff_mul_X_pow']

def stepFactor {R : Type*} [CommRing R] (n : ℕ) (q : R) (p : R[X]) (i : ℕ) : R[X] :=
  clip n (p*(1-C (q^i)*X))

theorem step_tri {n : ℕ} (p : BiPoly) (hp : triSupport n p) (i : ℕ) (hi : i≤n) :
    triSupport n (stepFactor n (X : ℤ[X]) p i) := by
  intro u v hv
  rw [stepFactor,clip_coeff]
  by_cases hu : u≤n
  · rw [if_pos hu,mul_sub,mul_one,coeff_sub,coeff_sub,hp u v hv]
    cases u with
    | zero => simp [shift_coeff_zero]
    | succ u =>
      rw [shift_coeff_succ]
      split
      · have H : n*u < v-i := by rw [Nat.mul_succ] at hv; omega
        rw [hp u _ H,sub_zero]
      · simp
  · rw [if_neg hu,coeff_zero]

theorem step_magnitude {n : ℕ} (p : BiPoly) (B : ℤ) (hB : 0≤B)
    (hp : magnitudeBound p B) (i : ℕ) :
    magnitudeBound (stepFactor n (X : ℤ[X]) p i) (2*B) := by
  intro u v
  rw [stepFactor,clip_coeff]
  by_cases hu : u≤n
  · rw [if_pos hu,mul_sub,mul_one,coeff_sub,coeff_sub]
    have h1 := hp u v
    have h2 : -B ≤ ((p*(C ((X : ℤ[X])^i)*X)).coeff u).coeff v ∧
        ((p*(C ((X : ℤ[X])^i)*X)).coeff u).coeff v ≤ B := by
      cases u with
      | zero => rw [shift_coeff_zero]; omega
      | succ u =>
        rw [shift_coeff_succ]
        split
        · exact hp u _
        · omega
    constructor <;> linarith
  · rw [if_neg hu,coeff_zero]
    omega

theorem J_zero {R : Type*} [CommSemiring R] (S : Finset Pattern) (q : R) :
    J S 0 q = 1 := by
  simp [J,wordAvoids,major,dcount]

#print axioms table_coeff_bounds
#print axioms table_coeff_zero
#print axioms boundedA_tri
#print axioms boundedA_magnitude
#print axioms step_tri
#print axioms step_magnitude
end
end SignedExtrema

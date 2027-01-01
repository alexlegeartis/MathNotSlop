import Count
import Mathlib.Data.Finset.Dedup
namespace SignedExtrema
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- One outgoing arc visits exactly one target, unless forbidden. -/
def scatterOne {R : Type*} [CommSemiring R] {S : Finset Pattern} {m : ℕ}
    (old : State S m → R) (q : R) (acc : State S m → R)
    (p : State S m × Choice m) : State S m → R :=
  if admissible p.1 p.2 then
    Function.update acc (nextState p.1 p.2)
      (acc (nextState p.1 p.2) + q^p.2.2.val * old p.1)
  else acc

def arcTerm {R : Type*} [CommSemiring R] {S : Finset Pattern} {m : ℕ}
    (old : State S m → R) (q : R) (t : State S m)
    (p : State S m × Choice m) : R :=
  if admissible p.1 p.2 ∧ nextState p.1 p.2=t then q^p.2.2.val * old p.1 else 0

theorem scatterOne_apply {R : Type*} [CommSemiring R] {S : Finset Pattern} {m : ℕ}
    (old : State S m → R) (q : R) (acc : State S m → R)
    (p : State S m × Choice m) (t : State S m) :
    scatterOne old q acc p t = acc t + arcTerm old q t p := by
  unfold scatterOne arcTerm
  by_cases ha : admissible p.1 p.2
  · by_cases ht : nextState p.1 p.2=t
    · simp [ha,ht]
    · simp [ha,ht,Function.update_of_ne (Ne.symm ht)]
  · simp [ha]

theorem scatterFold_apply {R : Type*} [CommSemiring R] {S : Finset Pattern} {m : ℕ}
    (old : State S m → R) (q : R) (l : List (State S m × Choice m))
    (acc : State S m → R) (t : State S m) :
    (l.foldl (scatterOne old q) acc) t =
      acc t + (l.map (arcTerm old q t)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    rw [ih,scatterOne_apply,add_assoc]

/-- List of precisely one visit per state/choice pair. -/
def arcs (S : Finset Pattern) (m : ℕ) : List (State S m × Choice m) := Finset.univ.toList

def scatter {R : Type*} [CommSemiring R] {S : Finset Pattern} {m : ℕ}
    (old : State S m → R) (q : R) : State S m → R :=
  (arcs S m).foldl (scatterOne old q) (fun _ => 0)

theorem scatter_table {R : Type*} [CommSemiring R] (S : Finset Pattern) (m n : ℕ) (q : R) :
    scatter (table S m q n) q = table S m q (n+1) := by
  funext t
  unfold scatter arcs
  rw [scatterFold_apply,zero_add,table]
  change _ = ∑ s : State S m, ∑ a : Choice m, arcTerm (table S m q n) q t (s,a)
  rw [← Fintype.sum_prod_type (arcTerm (table S m q n) q t)]
  simpa only [Finset.toList_toFinset] using
    (List.sum_toFinset (arcTerm (table S m q n) q t)
      (Finset.nodup_toList (Finset.univ : Finset (State S m × Choice m)))).symm

theorem card_choice (m : ℕ) : Fintype.card (Choice m)=2*(m+1) := by simp

theorem arcs_length (S : Finset Pattern) (m : ℕ) :
    (arcs S m).length = (m+2)^(requests S).card * (2*(m+1)) := by
  simp [arcs,Fintype.card_prod,card_states,card_choice]

/-- Dense coefficient additions, charging at most n*m+1 per visited arc
    in each of n stages. State tests and index shifts are separate. -/
def layerWork (S : Finset Pattern) (n m : ℕ) : ℕ :=
  n*(arcs S m).length*(n*m+1)

def layerStorage (S : Finset Pattern) (n m : ℕ) : ℕ :=
  2*Fintype.card (State S m)*(n*m+1)

theorem fixed_work_exact (S : Finset Pattern) (n m : ℕ) :
    layerWork S n m = n*(m+2)^(requests S).card*(2*(m+1))*(n*m+1) := by
  rw [layerWork,arcs_length]
  ring

theorem fixed_storage_exact (S : Finset Pattern) (n m : ℕ) :
    layerStorage S n m = 2*(m+2)^(requests S).card*(n*m+1) := by
  rw [layerStorage,card_states]

theorem state_bound_two (S : Finset Pattern) {m n : ℕ} (hm : m≤n)
    (hS : S.card≤2) : Fintype.card (State S m) ≤ 4*(n+1)^2 := by
  have hr := (requests_card_le S).trans hS
  rw [card_states]
  calc
    _ ≤ (m+2)^2 := Nat.pow_le_pow_right (by omega) hr
    _ ≤ (2*(n+1))^2 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring

theorem degreeGrid (n m : ℕ) (hm : m≤n) : n*m+1 ≤ (n+1)^2 := by
  have H := Nat.mul_le_mul_left n hm
  nlinarith

theorem layerWork_bound (S : Finset Pattern) {n m : ℕ} (hm : m≤n) (hS : S.card≤2) :
    layerWork S n m ≤ 8*(n+1)^6 := by
  rw [fixed_work_exact,← card_states]
  calc
    _ ≤ (n+1)*(4*(n+1)^2)*(2*(n+1))*(n+1)^2 := by
      gcongr
      · omega
      · exact state_bound_two S hm hS
      · exact degreeGrid n m hm
    _ = _ := by ring

theorem layerStorage_bound (S : Finset Pattern) {n m : ℕ} (hm : m≤n) (hS : S.card≤2) :
    layerStorage S n m ≤ 8*(n+1)^4 := by
  unfold layerStorage
  calc
    _ ≤ 2*(4*(n+1)^2)*(n+1)^2 := by
      gcongr
      · exact state_bound_two S hm hS
      · exact degreeGrid n m hm
    _ = _ := by ring

def seriesWork (S : Finset Pattern) (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n+1), layerWork S n m

/-- All n+1 monomial binomial multiplications, at most the truncated
    (n+1) by (n*n+1) coefficient grid for each. -/
def denominatorWork (n : ℕ) : ℕ := (n+1)*(n+1)*(n*n+1)

theorem seriesWork_bound (S : Finset Pattern) (n : ℕ) (hS : S.card≤2) :
    seriesWork S n ≤ 8*(n+1)^7 := by
  unfold seriesWork
  calc
    _ ≤ ∑ _ ∈ Finset.range (n+1), 8*(n+1)^6 :=
      Finset.sum_le_sum fun m hm => layerWork_bound S (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) hS
    _ = _ := by simp; ring

theorem denominatorWork_bound (n : ℕ) : denominatorWork n ≤ (n+1)^4 := by
  unfold denominatorWork
  calc
    _ ≤ (n+1)*(n+1)*(n+1)^2 := Nat.mul_le_mul_left _ (degreeGrid n n le_rfl)
    _ = _ := by ring

theorem totalWork_bound (S : Finset Pattern) (n : ℕ) (hS : S.card≤2) :
    seriesWork S n + denominatorWork n ≤ 9*(n+1)^7 := by
  have h₁ := seriesWork_bound S n hS
  have h₂ := denominatorWork_bound n
  have h₃ : (n+1)^4 ≤ (n+1)^7 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Two stage arrays plus three rectangular grids for the bounded series/output. -/
def totalStorage (S : Finset Pattern) (n m : ℕ) : ℕ :=
  layerStorage S n m + 3*(n+1)*(n*n+1)

theorem totalStorage_bound (S : Finset Pattern) {n m : ℕ} (hm : m≤n) (hS : S.card≤2) :
    totalStorage S n m ≤ 11*(n+1)^4 := by
  have h₁ := layerStorage_bound S hm hS
  have h₂ : 3*(n+1)*(n*n+1) ≤ 3*(n+1)^4 := by
    calc
      _ ≤ 3*(n+1)*(n+1)^2 := Nat.mul_le_mul_left _ (degreeGrid n n le_rfl)
      _ = 3*(n+1)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  unfold totalStorage
  omega

#print axioms scatter_table
#print axioms totalWork_bound
#print axioms totalStorage_bound
end
end SignedExtrema

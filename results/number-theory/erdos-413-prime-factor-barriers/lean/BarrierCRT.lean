import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
open scoped BigOperators
namespace OSP.Erdos413

theorem modEq_finset_prod_iff {ι : Type*} (P : Finset ι) (q : ι → ℕ)
    (hp : Set.Pairwise (P : Set ι) (fun i j => (q i).Coprime (q j))) (a b : ℕ) :
    (a ≡ b [MOD ∏ i ∈ P, q i]) ↔ ∀ i ∈ P, a ≡ b [MOD q i] := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert p P hn ih =>
      have hP : Set.Pairwise (P : Set ι) (fun i j => (q i).Coprime (q j)) :=
        fun i hi j hj hne => hp (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hne
      have hq : (q p).Coprime (∏ i ∈ P, q i) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro a ha
        exact hp (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem ha)
          (fun ee => hn (ee ▸ ha))
      rw [Finset.prod_insert hn, ← Nat.modEq_and_modEq_iff_modEq_mul hq, ih hP]
      simp

theorem crt_indicator {ι : Type*} (P : Finset ι) (q a : ι → ℕ)
    (hq : ∀ i ∈ P, q i ≠ 0)
    (hp : Set.Pairwise (P : Set ι) (fun i j => (q i).Coprime (q j))) :
    ∃ r < ∏ i ∈ P, q i, ∀ n : ℕ,
      (∀ i ∈ P, n ≡ a i [MOD q i]) ↔ n % (∏ i ∈ P, q i) = r := by
  let r := Nat.chineseRemainderOfFinset a q P hq hp
  have hr : (r : ℕ) < ∏ i ∈ P, q i := Nat.chineseRemainderOfFinset_lt_prod a q hq hp
  exact ⟨r, hr, fun n => by
    have hh := modEq_finset_prod_iff P q hp n (r : ℕ)
    change (∀ i ∈ P, n ≡ a i [MOD q i]) ↔ n % (∏ i ∈ P, q i) = r
    constructor
    · intro h
      have h' := hh.mpr fun i hi => (h i hi).trans (r.prop i hi).symm
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using h'
    · intro h i hi
      have h' : n ≡ (r : ℕ) [MOD ∏ i ∈ P, q i] := by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using h
      exact (hh.mp h' i hi).trans (r.prop i hi)⟩

theorem sum_full_periods (f : ℕ → ℝ) (q : ℕ)
    (hper : ∀ i, f (q+i) = f i) (k : ℕ) :
    (∑ i ∈ Finset.range (k*q), f i) = k * (∑ i ∈ Finset.range q, f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.succ_mul, Nat.add_comm (k*q) q, Finset.sum_range_add]
      simp_rw [hper]
      rw [ih, Nat.cast_succ, add_mul, one_mul, add_comm]

theorem period_sum_discrepancy (f : ℕ → ℝ) (q N : ℕ) (hq : 0 < q)
    (hper : ∀ i, f (q+i) = f i) (hnn : ∀ i, 0 ≤ f i) :
    |(∑ i ∈ Finset.range N, f i) -
        (N : ℝ) / q * (∑ i ∈ Finset.range q, f i)| ≤
           ∑ i ∈ Finset.range q, f i := by
  let M := ∑ i ∈ Finset.range q, f i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hnn i
  have hshift (k i : ℕ) : f (k*q+i) = f i := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.succ_mul, Nat.add_comm (k*q) q, Nat.add_assoc, hper, ih]
  let k := N/q
  let r := N%q
  have heq : k*q+r=N := by
    dsimp [k,r]
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div N q
  have hsplit : (∑ i ∈ Finset.range N, f i) = k*M + ∑ i ∈ Finset.range r, f i := by
    rw [← heq, Finset.sum_range_add]
    simp_rw [hshift]
    rw [sum_full_periods f q hper]
  have hrq : r ≤ q := (Nat.mod_lt N hq).le
  have hrq' : (r:ℝ) ≤ q := by exact_mod_cast hrq
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hq0 : (q:ℝ) ≠ 0 := ne_of_gt hqr
  have hh : (N:ℝ)/q = k + (r:ℝ)/q := by
    have heqR : (k:ℝ)*q+r=N := by exact_mod_cast heq
    apply (div_eq_iff hq0).2
    rw [add_mul, div_mul_cancel₀ _ hq0]
    exact heqR.symm
  have htail0 : 0 ≤ ∑ i ∈ Finset.range r, f i := Finset.sum_nonneg fun i _ => hnn i
  have htail1 : (∑ i ∈ Finset.range r, f i) ≤ M :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrq) (fun i _ _ => hnn i)
  have hmain0 : 0 ≤ (r:ℝ)/q*M := mul_nonneg (div_nonneg (Nat.cast_nonneg _) hqr.le) hM
  have hmain1 : (r:ℝ)/q*M ≤ M := by
    have hh1 : (r:ℝ)/q ≤ 1 := (div_le_iff₀ hqr).2 (by simpa using hrq')
    simpa using mul_le_mul_of_nonneg_right hh1 hM
  change |(∑ i ∈ Finset.range N, f i) - (N:ℝ)/q*M| ≤ M
  rw [hsplit, hh, add_mul, add_sub_add_left_eq_sub]
  apply abs_le.mpr
  refine ⟨?_, (sub_le_self _ hmain0).trans htail1⟩
  apply (le_sub_iff_add_le).2
  rw [add_comm, ← sub_eq_add_neg]
  exact (sub_nonpos.mpr hmain1).trans htail0

theorem crt_pattern_error {ι : Type*} (P : Finset ι) (q a : ι → ℕ)
    (hq : ∀ i ∈ P, q i ≠ 0)
    (hp : Set.Pairwise (P : Set ι) (fun i j => (q i).Coprime (q j))) (N : ℕ) :
    |(∑ n ∈ Finset.range N, if ∀ i ∈ P, n ≡ a i [MOD q i] then (1:ℝ) else 0)
      - (N:ℝ)/(∏ i ∈ P, q i : ℕ)| ≤ 1 := by
  classical
  let Q := ∏ i ∈ P, q i
  obtain ⟨r, hr, h⟩ := crt_indicator P q a hq hp
  change r < Q at hr
  let f : ℕ → ℝ := fun n => if n % Q = r then 1 else 0
  have hn : ∀ n : ℕ, (if ∀ i ∈ P, n ≡ a i [MOD q i] then (1:ℝ) else 0) = f n := by
    intro n
    simp only [f, h n, Q]
  have hper : ∀ n, f (Q+n) = f n := by
    intro n
    rw [add_comm]
    simp [f]
  have hnn : ∀ n, 0 ≤ f n := by
    intro n
    simp only [f]
    split <;> simp
  have hm : (∑ n ∈ Finset.range Q, f n) = 1 := by
    calc
      _ = ∑ n ∈ Finset.range Q, if n = r then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [show f n = (if n % Q = r then (1:ℝ) else 0) from rfl,
          Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
      _ = 1 := by simp [Finset.mem_range.mpr hr]
  simp_rw [hn]
  simpa only [hm, mul_one] using period_sum_discrepancy f Q N (Nat.zero_lt_of_lt hr) hper hnn

#print axioms crt_pattern_error

#print axioms crt_indicator
#print axioms period_sum_discrepancy
end OSP.Erdos413

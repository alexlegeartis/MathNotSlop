import Core

open Finset Nat
open scoped BigOperators
namespace ErdosShift

noncomputable def w (s : ℕ) : ℕ → ℝ
  | 0 => 1
  | a+1 => (f (a+1) : ℝ)^s - (f a : ℝ)^s

theorem f_mono : Monotone f := fun _ _ h => max_le_max_left 1 h

theorem w_nonneg (s a : ℕ) : 0 ≤ w s a := by
  cases a with
  | zero => simp [w]
  | succ a =>
    simp only [w, sub_nonneg]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast f_mono (Nat.le_succ a)) _

@[simp] theorem w_zero (s : ℕ) : w s 0 = 1 := rfl
@[simp] theorem w_one (s : ℕ) : w s 1 = 0 := by simp [w,f]

theorem w_le_pow (s a : ℕ) (ha : 0 < a) : w s a ≤ (a:ℝ)^s := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [w, show f (b+1) = b+1 by exact max_eq_right (by omega)]
  exact sub_le_self _ (by positivity)

theorem sum_w (s b : ℕ) : ∑ a ∈ range (b+1), w s a = (f b : ℝ)^s := by
  induction b with
  | zero => simp [f]
  | succ b ih =>
    rw [show b.succ+1 = (b+1)+1 by omega, Finset.sum_range_succ, ih, w]
    ring

theorem local_dvd_sum {n p B : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hB : n.factorization p < B) (s : ℕ) :
    (∑ a ∈ range B, if p^a ∣ n then w s a else 0) = (f (n.factorization p) : ℝ)^s := by
  simp_rw [hp.pow_dvd_iff_le_factorization hn]
  rw [← sum_w]
  have h : range (n.factorization p+1) ⊆ range B := by
    intro a ha
    simp only [Finset.mem_range] at ha ⊢
    omega
  calc
    (∑ a ∈ range B, if a ≤ n.factorization p then w s a else 0) =
      ∑ a ∈ range (n.factorization p+1), (if a ≤ n.factorization p then w s a else 0) := by
        symm
        exact Finset.sum_subset h (fun a ha hnot => if_neg (by simpa using hnot))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [if_pos (by simpa using ha)]

theorem pairwise_prime_pow {ι : Type*} (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (a : ι → ℕ) :
    Pairwise (fun i j => Nat.Coprime (p i ^ a i) (p j ^ a j)) := by
  intro i j hij
  exact ((Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hij (hinj h))).pow _ _

theorem prod_pow_dvd_iff {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (a : ι → ℕ) (n : ℕ) :
    (∏ i, p i ^ a i) ∣ n ↔ ∀ i, p i ^ a i ∣ n := by
  classical
  constructor
  · intro h i
    exact (Finset.dvd_prod_of_mem _ (mem_univ i)).trans h
  · intro h
    have H (S : Finset ι) : (∏ i ∈ S, p i ^ a i) ∣ n := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        rw [Finset.prod_insert hi]
        apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (h i) ih
        apply Nat.Coprime.prod_right
        intro j hj
        exact pairwise_prime_pow p hp hinj a (by rintro rfl; exact hi hj)
    exact H univ

noncomputable def weight (s : ℕ) {ι : Type*} [Fintype ι] (a : ι → ℕ) : ℝ :=
  ∏ i, w s (a i)

theorem weight_nonneg (s : ℕ) {ι : Type*} [Fintype ι] (a : ι → ℕ) : 0 ≤ weight s a := by
  unfold weight
  apply Finset.prod_nonneg
  intro i hi
  exact w_nonneg _ _

noncomputable def W (s : ℕ) {ι : Type*} [Fintype ι] (p : ι → ℕ) (B : ℕ) (n : ℕ) : ℝ :=
  ∏ i, ∑ a : Fin B, if p i ^ (a:ℕ) ∣ n then w s a else 0

theorem W_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (s B n : ℕ) :
    W s p B n =
      ∑ a : ι → Fin B, if (∏ i, p i ^ (a i:ℕ)) ∣ n then weight s (fun i => (a i:ℕ)) else 0 := by
  classical
  unfold W
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : ∀ i, p i ^ (a i:ℕ) ∣ n
  · rw [if_pos ((prod_pow_dvd_iff p hp hinj _ _).mpr h)]
    simp only [h, if_true, weight]
  · rw [if_neg (fun hd => h ((prod_pow_dvd_iff p hp hinj _ _).mp hd))]
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)

theorem W_is_weight {S : Finset ℕ} {n B : ℕ} (hn : n ≠ 0)
    (hp : ∀ p ∈ S, p.Prime) (hs : n.primeFactors ⊆ S)
    (hB : ∀ p ∈ S, n.factorization p < B) (s : ℕ) :
    W s (fun p : S => p.val) B n = (d0 n : ℝ)^s := by
  classical
  unfold W d0
  simp only [Nat.cast_prod, ← Finset.prod_pow]
  rw [Finset.prod_coe_sort (s := S) (f := fun p : ℕ => ∑ a : Fin B, if p^(a:ℕ) ∣ n then w s a else 0)]
  calc
    (∏ p ∈ S, ∑ a : Fin B, if p^(a:ℕ) ∣ n then w s a else 0) =
      (∏ p ∈ S, (f (n.factorization p) : ℝ)^s) := by
        apply Finset.prod_congr rfl
        intro p hps
        rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => if p^a ∣ n then w s a else 0)]
        exact local_dvd_sum hn (hp p hps) (hB p hps) s
    _ = ∏ p ∈ n.primeFactors, (f (n.factorization p) : ℝ)^s := by
      symm
      apply Finset.prod_subset hs
      intro p hp hnot
      have hz : n.factorization p = 0 := by
        rw [← Nat.support_factorization] at hnot
        exact Finsupp.notMem_support_iff.mp hnot
      simp [hz,f]

theorem mean_W_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (s B X : ℕ) :
    (∑ n ∈ range X, W s p B (n+1)) ≤
      (X:ℝ) * ∏ i, ∑ a : Fin B, w s a / (p i : ℝ) ^ (a:ℕ) := by
  classical
  simp_rw [W_expansion p hp hinj]
  rw [Finset.sum_comm, Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  let d : ℕ := ∏ i, p i ^ (a i:ℕ)
  let v : ℝ := weight s (fun i => (a i:ℕ))
  have hd : 0 < d := Finset.prod_pos fun i _ => pow_pos (hp i).pos _
  have hv : 0 ≤ v := weight_nonneg _ _
  change (∑ n ∈ range X, if d ∣ n+1 then v else 0) ≤
    (X:ℝ) * ∏ i, w s (a i) / (p i:ℝ) ^ (a i:ℕ)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_multiples]
  rw [Finset.prod_div_distrib]
  simp_rw [← Nat.cast_pow]
  rw [← Nat.cast_prod]
  change ((X/d : ℕ):ℝ)*v ≤ (X:ℝ)*(v/(d:ℝ))
  have hfloor : ((X/d : ℕ):ℝ) ≤ (X:ℝ)/(d:ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hd)]
    exact_mod_cast Nat.div_mul_le_self X d
  calc
    ((X/d : ℕ):ℝ)*v ≤ ((X:ℝ)/(d:ℝ))*v := mul_le_mul_of_nonneg_right hfloor hv
    _ = _ := by ring

end ErdosShift

import Removal
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators
namespace BalancedPrimeMass

noncomputable def natRpow (r : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ)^r
  map_one' := by simp
  map_mul' a b := by
    push_cast
    exact Real.mul_rpow (by positivity) (by positivity)

theorem finite_prime_series (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) {r : ℝ} (hr : r<0) :
    HasSum (fun m : Nat.factoredNumbers s => ((m : ℕ): ℝ)^r)
      (∏ p∈s, (1-(p : ℝ)^r)⁻¹) := by
  have hh : ∀ {p : ℕ}, p.Prime → ‖natRpow r p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)^r‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) hr
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hh s).2
  rwa [Finset.filter_true_of_mem hs] at h

open scoped Classical in
theorem weighted_count_upper (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) {r : ℝ} (hr : r<0) (x : ℕ) :
    (∑ n∈(Finset.Icc 1 x).filter (Supported (fun p => p ∈ s)), (n : ℝ)^r)
      ≤ ∏ p∈s, (1-(p : ℝ)^r)⁻¹ := by
  classical
  let T := (Finset.Icc 1 x).filter (Supported (fun p => p∈s))
  let f : {n // n∈T} ↪ Nat.factoredNumbers s :=
    ⟨fun n => ⟨n.val, Nat.mem_factoredNumbers'.mpr (Finset.mem_filter.mp n.prop).2⟩,
      fun a b h => Subtype.ext (congrArg (fun u : Nat.factoredNumbers s => u.val) h)⟩
  have h := finite_prime_series s hs hr
  have hb := h.summable.sum_le_tsum (T.attach.map f) (fun n _ => by positivity)
  rw [h.tsum_eq,Finset.sum_map] at hb
  change (∑ n∈T.attach, (n.val : ℝ)^r) ≤ _ at hb
  rw [Finset.sum_attach T (fun n : ℕ => (n : ℝ)^r)] at hb
  exact hb

open scoped Classical in
theorem rankin_count (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) {r : ℝ} (hr : 0<r) {x : ℕ}
    (hx : 0<x) :
    (((Finset.Icc 1 x).filter (Supported (fun p => p∈s))).card : ℝ) ≤
      (x : ℝ)^r * ∏ p∈s, (1-(p : ℝ)^(-r))⁻¹ := by
  classical
  let T := (Finset.Icc 1 x).filter (Supported (fun p => p∈s))
  have hsum := weighted_count_upper s hs (neg_lt_zero.mpr hr) x
  have h1 : (T.card : ℝ)*(x : ℝ)^(-r) ≤ ∑ n∈T, (n : ℝ)^(-r) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hlo) (by exact_mod_cast hhi) (by linarith)
  have hh : (0 : ℝ) < (x : ℝ)^r := Real.rpow_pos_of_pos (by exact_mod_cast hx) r
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have h := (le_div_iff₀ (Real.rpow_pos_of_pos hx' (-r))).mpr (h1.trans hsum)
  rw [Real.rpow_neg hx'.le,div_inv_eq_mul,mul_comm] at h
  exact h

#print axioms finite_prime_series
#print axioms rankin_count

open scoped Classical in
theorem avoidance_harmonic_bound (s : Finset ℕ) (hs0 : ∀ p∈s,Nat.Prime p) (t : ℕ) :
    (∑ m∈(Finset.Icc 1 t).filter (Avoid s), (m : ℝ)⁻¹) ≤
      ∏ p∈((Finset.Icc 1 t).filter (fun p => Nat.Prime p ∧ p ∉ s)),
        (1-(p : ℝ)⁻¹)⁻¹ := by
  let S := (Finset.Icc 1 t).filter (fun p => Nat.Prime p ∧ p∉s)
  have hs : ∀ p∈S,Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2.1
  have he : (Finset.Icc 1 t).filter (Avoid s) =
      (Finset.Icc 1 t).filter (Supported (fun p => p∈S)) := by
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm,ha⟩
      obtain ⟨hm1,hmt⟩ := Finset.mem_Icc.mp hm
      refine ⟨hm,fun p hp hd => ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd hm1 hd).trans hmt⟩,
        hp,fun hh => ha p hh hd⟩
    · rintro ⟨hm,hs'⟩
      exact ⟨hm,fun p hp hd => (Finset.mem_filter.mp (hs' p (hs0 p hp) hd)).2.2 hp⟩
  rw [he]
  simpa only [Real.rpow_neg_one] using weighted_count_upper S hs (r := -1) (by norm_num) t

#print axioms avoidance_harmonic_bound
end BalancedPrimeMass

import BarrierCRTWeighted
open scoped BigOperators
namespace OSP.Erdos413
open scoped Classical in
theorem product_residue_transfer {ι : Type*} (P : Finset ι) (q : ι → ℕ)
    (hq : ∀ i ∈ P, q i ≠ 0)
    (hp : Set.Pairwise (P : Set ι) (fun i j => (q i).Coprime (q j)))
    (f : ι → ℕ → ℝ) (N : ℕ) :
    |(∑ n ∈ Finset.range N, ∏ i ∈ P, f i (n % q i)) -
      (N : ℝ) / (∏ i ∈ P, q i : ℕ) *
        (∏ i ∈ P, ∑ r ∈ Finset.range (q i), f i r)| ≤
        ∏ i ∈ P, ∑ r ∈ Finset.range (q i), |f i r| := by
  classical
  let R (i : ι) := Finset.range (q i)
  let a (k : ∀ i ∈ P, ℕ) (i : ι) := if hi : i ∈ P then k i hi else 0
  let w (k : ∀ i ∈ P, ℕ) := ∏ x ∈ P.attach, f x.1 (k x.1 x.2)
  have hmass : (∏ i ∈ P, ∑ r ∈ R i, f i r) = ∑ k ∈ P.pi R, w k :=
    Finset.prod_sum P R f
  have hmassabs : (∏ i ∈ P, ∑ r ∈ R i, |f i r|) = ∑ k ∈ P.pi R, |w k| := by
    rw [Finset.prod_sum]
    simp only [w, Finset.abs_prod]
  have hev (n : ℕ) : (∏ i ∈ P, f i (n % q i)) =
      ∑ k ∈ P.pi R, w k * (if ∀ i ∈ P, n ≡ a k i [MOD q i] then 1 else 0) := by
    let sn : ∀ i ∈ P, ℕ := fun i _ => n % q i
    have hsn : sn ∈ P.pi R := Finset.mem_pi.mpr fun i hi =>
      Finset.mem_range.mpr (Nat.mod_lt n (Nat.pos_of_ne_zero (hq i hi)))
    have hh (k : ∀ i ∈ P, ℕ) (hk : k ∈ P.pi R) :
        (∀ i ∈ P, n ≡ a k i [MOD q i]) ↔ k = sn := by
      constructor
      · intro hh
        funext i hi
        have hn := hh i hi
        have hki := Finset.mem_range.mp (Finset.mem_pi.mp hk i hi)
        simp only [Nat.ModEq, a, dif_pos hi, Nat.mod_eq_of_lt hki] at hn
        exact hn.symm
      · rintro rfl i hi
        simp [Nat.ModEq, a, hi, sn]
    calc
      _ = w sn := (Finset.prod_attach P (fun i => f i (n % q i))).symm
      _ = _ := by
        symm
        trans ∑ k ∈ P.pi R, if k = sn then w k else 0
        · apply Finset.sum_congr rfl
          intro k hk
          by_cases hs : k = sn
          · rw [if_pos ((hh k hk).2 hs), if_pos hs, mul_one]
          · rw [if_neg (fun hc => hs ((hh k hk).1 hc)), if_neg hs, mul_zero]
        · simp [hsn]
  have hsum : (∑ n ∈ Finset.range N, ∏ i ∈ P, f i (n % q i)) =
      ∑ k ∈ P.pi R, w k * (∑ n ∈ Finset.range N,
        if ∀ i ∈ P, n ≡ a k i [MOD q i] then (1:ℝ) else 0) := by
    simp_rw [hev]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  change |(∑ n ∈ Finset.range N, ∏ i ∈ P, f i (n % q i)) -
      (N:ℝ)/(∏ i ∈ P, q i : ℕ) * (∏ i ∈ P, ∑ r ∈ R i, f i r)| ≤
        ∏ i ∈ P, ∑ r ∈ R i, |f i r|
  rw [hsum, hmass, hmassabs]
  exact weighted_crt_patterns_error P q hq hp (P.pi R) a w N

#print axioms product_residue_transfer
end OSP.Erdos413

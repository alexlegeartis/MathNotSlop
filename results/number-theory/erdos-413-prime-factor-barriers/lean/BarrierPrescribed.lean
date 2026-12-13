import BarrierTruncTransfer
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def residueMean {ι : Type*} (q : ι → ℕ) (f : ι → ℕ → ℝ) (i : ι) : ℝ :=
  (∑ j ∈ Finset.range (q i), f i j) / q i
noncomputable def residueMass {ι : Type*} (q : ι → ℕ) (f : ι → ℕ → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.range (q i), |f i j|

theorem normalized_product_transfer {ι : Type*} (P : Finset ι) (q : ι → ℕ)
    (hq : ∀ i ∈ P, q i ≠ 0)
    (hp : Set.Pairwise (P : Set ι) (fun i j => (q i).Coprime (q j)))
    (f : ι → ℕ → ℝ) (N : ℕ) :
    |(∑ n ∈ Finset.range N, ∏ i ∈ P, f i (n % q i)) -
      N * (∏ i ∈ P, residueMean q f i)| ≤ ∏ i ∈ P, residueMass q f i := by
  simpa only [residueMean, residueMass, Finset.prod_div_distrib, Nat.cast_prod,
    ← mul_div_assoc, ← div_mul_eq_mul_div] using product_residue_transfer P q hq hp f N

theorem prescribed_term_transfer {ι : Type*} [DecidableEq ι] (F T : Finset ι) (q : ι → ℕ)
    (hd : Disjoint F T) (hq : ∀ i ∈ F ∪ T, q i ≠ 0)
    (hp : Set.Pairwise ((F ∪ T : Finset ι) : Set ι) (fun i j => (q i).Coprime (q j)))
    (f u : ι → ℕ → ℝ) (N : ℕ) :
    |(∑ n ∈ Finset.range N, (∏ i ∈ F, f i (n % q i)) * ∏ i ∈ T, u i (n % q i)) -
      N * ((∏ i ∈ F, residueMean q f i) * ∏ i ∈ T, residueMean q u i)| ≤
        (∏ i ∈ F, residueMass q f i) * ∏ i ∈ T, residueMass q u i := by
  let g (i : ι) (n : ℕ) := if i ∈ F then f i n else u i n
  have hf i (hi : i ∈ F) n : g i n = f i n := if_pos hi
  have hu i (hi : i ∈ T) n : g i n = u i n := if_neg (fun h => Finset.disjoint_left.mp hd h hi)
  have he (n : ℕ) : (∏ i ∈ F ∪ T, g i (n % q i)) =
      (∏ i ∈ F, f i (n % q i)) * ∏ i ∈ T, u i (n % q i) := by
    rw [Finset.prod_union hd]
    congr 1 <;> apply Finset.prod_congr rfl
    · exact fun i hi => hf i hi _
    · exact fun i hi => hu i hi _
  have hm : (∏ i ∈ F ∪ T, residueMean q g i) =
      (∏ i ∈ F, residueMean q f i) * ∏ i ∈ T, residueMean q u i := by
    rw [Finset.prod_union hd]
    congr 1 <;> apply Finset.prod_congr rfl
    · intro i hi; simp only [residueMean, hf i hi]
    · intro i hi; simp only [residueMean, hu i hi]
  have ha : (∏ i ∈ F ∪ T, residueMass q g i) =
      (∏ i ∈ F, residueMass q f i) * ∏ i ∈ T, residueMass q u i := by
    rw [Finset.prod_union hd]
    congr 1 <;> apply Finset.prod_congr rfl
    · intro i hi; simp only [residueMass, hf i hi]
    · intro i hi; simp only [residueMass, hu i hi]
  simpa only [he,hm,ha] using normalized_product_transfer (F ∪ T) q hq hp g N

#print axioms prescribed_term_transfer
end OSP.Erdos413

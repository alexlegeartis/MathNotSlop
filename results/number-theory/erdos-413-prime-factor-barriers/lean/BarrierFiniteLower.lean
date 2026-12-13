import BarrierPrescribedUpperLower
import Mathlib.Tactic.Linarith
open scoped BigOperators
namespace OSP.Erdos413

theorem finite_lower_prescribed {ι : Type*} [DecidableEq ι] (F P : Finset ι) (q : ι → ℕ)
    (hd : Disjoint F P) (hq : ∀ i ∈ F ∪ P, q i ≠ 0)
    (hp : Set.Pairwise ((F ∪ P : Finset ι) : Set ι) (fun i j => (q i).Coprime (q j)))
    (f u : ι → ℕ → ℝ) (N k : ℕ)
    (hf : ∀ i ∈ F, ∀ j < q i, 0 ≤ f i j)
    (hu : ∀ i ∈ P, ∀ j < q i, u i j ∈ Set.Icc (0:ℝ) 1) :
    let A := ∏ i ∈ F, residueMean q f i
    let B := ∏ i ∈ P, (1 - residueMean q u i)
    let L := ∑ t ∈ P.powersetCard (2*k+1), ∏ i ∈ t, residueMean q u i
    let E := ∑ t ∈ P.powerset, if t.card ≤ 2*k+1 then
                (∏ i ∈ F, residueMass q f i) * ∏ i ∈ t, residueMass q u i else 0
    N * (A * (B-L)) - E ≤
      ∑ n ∈ Finset.range N, (∏ i ∈ F, f i (n % q i)) * ∏ i ∈ P, (1-u i (n % q i)) := by
  dsimp only
  have hqF i (hi : i ∈ F) : 0 < q i := Nat.pos_of_ne_zero (hq i (Finset.mem_union_left P hi))
  have hqP i (hi : i ∈ P) : 0 < q i := Nat.pos_of_ne_zero (hq i (Finset.mem_union_right F hi))
  have hAf : 0 ≤ ∏ i ∈ F, residueMean q f i := by
    refine Finset.prod_nonneg ?_
    intro i hi
    exact div_nonneg
      (Finset.sum_nonneg fun j hj => hf i hi j (Finset.mem_range.mp hj)) (Nat.cast_nonneg _)
  have hBu (i : ι) (hi : i ∈ P) : residueMean q u i ∈ Set.Icc (0:ℝ) 1 := by
    have hpos : (0:ℝ) < q i := Nat.cast_pos.mpr (hqP i hi)
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun j hj => (hu i hi j (Finset.mem_range.mp hj)).1)
        hpos.le
    · apply (div_le_iff₀ hpos).2
      have hh := Finset.sum_le_sum (s := Finset.range (q i))
        (fun j hj => (hu i hi j (Finset.mem_range.mp hj)).2)
      simpa using hh
  have h0 := (symmetric_bonferroni P (residueMean q u) hBu).1 k
  rw [← symmetric_adjacent_gap P (residueMean q u) k]
  have h1 : (∏ i ∈ P, (1 - residueMean q u i)) -
      (symTrunc P (residueMean q u) (2*k) - symTrunc P (residueMean q u) (2*k+1)) ≤
      symTrunc P (residueMean q u) (2*k+1) := by
    linarith
  have htrans := (abs_le.mp (prescribed_trunc_transfer F P q hd hq hp f u N (2*k+1))).1
  have hc := (le_sub_iff_add_le).mp htrans
  have lower :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hAf)
      (Nat.cast_nonneg N)) (∑ t ∈ P.powerset, if t.card ≤ 2*k+1 then
                (∏ i ∈ F, residueMass q f i) * ∏ i ∈ t, residueMass q u i else 0)
  refine lower.trans ?_
  have hsafe :
      N * ((∏ i ∈ F, residueMean q f i) * symTrunc P (residueMean q u) (2*k+1)) -
        (∑ t ∈ P.powerset, if t.card ≤ 2*k+1 then
                (∏ i ∈ F, residueMass q f i) * ∏ i ∈ t, residueMass q u i else 0) ≤
      ∑ n ∈ Finset.range N, (∏ i ∈ F, f i (n % q i)) *
           symTrunc P (fun i => u i (n % q i)) (2*k+1) := by
    simpa only [sub_eq_add_neg, add_comm] using hc
  refine hsafe.trans ?_
  apply Finset.sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left
  · exact (symmetric_bonferroni P (fun i => u i (n % q i))
      (fun i hi => hu i hi _ (Nat.mod_lt n (hqP i hi)))).2 k
  · exact Finset.prod_nonneg (fun i hi => hf i hi _ (Nat.mod_lt n (hqF i hi)))

#print axioms finite_lower_prescribed
end OSP.Erdos413

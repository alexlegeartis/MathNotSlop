import BarrierPrescribed
import BarrierTail
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace OSP.Erdos413

theorem prescribed_trunc_transfer {ι : Type*} [DecidableEq ι] (F P : Finset ι) (q : ι → ℕ)
    (hd : Disjoint F P) (hq : ∀ i ∈ F ∪ P, q i ≠ 0)
    (hp : Set.Pairwise ((F ∪ P : Finset ι) : Set ι) (fun i j => (q i).Coprime (q j)))
    (f u : ι → ℕ → ℝ) (N k : ℕ) :
    |(∑ n ∈ Finset.range N, (∏ i ∈ F, f i (n % q i)) *
           symTrunc P (fun i => u i (n % q i)) k) -
       N * ((∏ i ∈ F, residueMean q f i) * symTrunc P (residueMean q u) k)| ≤
        ∑ t ∈ P.powerset, if t.card ≤ k then
          (∏ i ∈ F, residueMass q f i) * ∏ i ∈ t, residueMass q u i else 0 := by
  classical
  unfold symTrunc
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro t ht
  by_cases hk : t.card ≤ k
  · simp only [hk, if_true]
    have hs (n : ℕ) : (∏ i ∈ F, f i (n % q i)) *
        ((-1 : ℝ)^t.card * ∏ i ∈ t, u i (n % q i)) =
      (-1 : ℝ)^t.card * ((∏ i ∈ F, f i (n % q i)) * ∏ i ∈ t, u i (n % q i)) := by ring
    simp_rw [hs, ← Finset.mul_sum]
    have hr : (N : ℝ) * ((∏ i ∈ F, residueMean q f i) *
        ((-1 : ℝ)^t.card * ∏ i ∈ t, residueMean q u i)) =
      (-1 : ℝ)^t.card * (N * ((∏ i ∈ F, residueMean q f i) * ∏ i ∈ t, residueMean q u i)) := by ring
    rw [hr, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have ht' := Finset.mem_powerset.mp ht
    have hu : F ∪ t ⊆ F ∪ P := Finset.union_subset_union (fun _ hm => hm) ht'
    exact prescribed_term_transfer F t q (hd.mono_right ht') (fun i hi => hq i (hu hi))
      (fun i hi j hj hij => hp (hu hi) (hu hj) hij) f u N
  · simp [hk]

#print axioms prescribed_trunc_transfer
end OSP.Erdos413

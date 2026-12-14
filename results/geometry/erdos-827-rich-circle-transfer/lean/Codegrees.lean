import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators
namespace OSP.Erdos827
variable {d n : ℕ}

noncomputable section
def Free (I : Finset (Fin d)) (k : Fin d) := {j : Fin d // j ∉ insert k I}

instance (I : Finset (Fin d)) (k : Fin d) : Fintype (Free I k) := by
  unfold Free
  infer_instance

theorem free_card (I : Finset (Fin d)) (k : Fin d) (hk : k ∉ I) :
    Fintype.card (Free I k) = d-(I.card+1) := by
  change Fintype.card {j : Fin d // j ∉ insert k I} = _
  rw [Fintype.card_subtype_compl (fun j => j ∈ insert k I), Fintype.card_coe]
  rw [Finset.card_insert_of_notMem hk]
  simp

theorem count_completions (S : Finset (Fin d → Fin n)) (I : Finset (Fin d))
    (k : Fin d) (hk : k ∉ I) (a : Fin d → Fin n) (N : ℕ)
    (fixed : ∀ x ∈ S, ∀ i ∈ I, x i = a i)
    (completion : ∀ x ∈ S, ∃ A : Finset (Fin n), A.card ≤ N ∧
      ∀ y ∈ S, (∀ j, j ≠ k → y j = x j) → y k ∈ A) :
    S.card ≤ N * n^(d-(I.card+1)) := by
  classical
  let f (x : Fin d → Fin n) : Free I k → Fin n := fun j => x j.1
  let T := (Finset.univ : Finset (Free I k → Fin n))
  have h0 : ∀ t ∈ T, (S.filter (fun x => f x = t)).card ≤ N := by
    intro t ht
    let R := S.filter (fun x => f x = t)
    change R.card ≤ N
    by_cases hR : R.Nonempty
    · obtain ⟨x,hx⟩:=hR
      have HX := Finset.mem_filter.mp hx
      have heq : ∀ y ∈ R, ∀ j, j ≠ k → y j = x j := by
        intro y hy j hj
        have HY := Finset.mem_filter.mp hy
        by_cases hI : j ∈ I
        · rw [fixed y HY.1 j hI, fixed x HX.1 j hI]
        · have hjf : j ∉ insert k I := by simp [hj,hI]
          have hjj := congrFun (HY.2.trans HX.2.symm) (⟨j,hjf⟩ : Free I k)
          exact hjj
      obtain ⟨A,hA,HA⟩ := completion x HX.1
      apply le_trans _ hA
      apply Finset.card_le_card_of_injOn (fun y => y k)
      · intro y hy
        exact HA y (Finset.mem_filter.mp hy).1 (heq y hy)
      · intro y hy z hz hh
        funext i
        by_cases hi : i = k
        · simpa [hi] using hh
        · exact (heq y hy i hi).trans (heq z hz i hi).symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hR,Finset.card_empty]
      exact Nat.zero_le _
  calc
    S.card = ∑ t ∈ T, (S.filter (fun x => f x = t)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _t ∈ T, N := Finset.sum_le_sum h0
    _ = N * n^(d-(I.card+1)) := by
      simp [T,free_card I k hk,Nat.mul_comm]

#print axioms count_completions
end
end OSP.Erdos827

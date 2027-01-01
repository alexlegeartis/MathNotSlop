import SourceScope
import Mathlib.SetTheory.Cardinal.Finite

open Finset Function
namespace Christensen

/-- Exact source interpretation as all unordered partitions into nonempty
    blocks, with no representative convention in the statement. -/
noncomputable def sourceAvoidCount {k l : ℕ} (n : ℕ)
    (Q : Setoid.Partitions (Fin k)) (R : Setoid.Partitions (Fin l)) : ℕ :=
  Nat.card {P : Setoid.Partitions (Fin n) // ¬sourceContains P Q ∧ ¬sourceContains P R}

noncomputable def sourceBell (n : ℕ) : ℕ := Nat.card (Setoid.Partitions (Fin n))

noncomputable def sourceAvoidEquiv {k l : ℕ} (n : ℕ) (Q : Part k) (R : Part l) :
    (↑(avoid Q R : Finset (Part n)) : Type) ≃
      {P : Setoid.Partitions (Fin n) // ¬sourceContains P (partitionEquiv k Q) ∧
        ¬sourceContains P (partitionEquiv l R)} :=
  (partitionEquiv n).subtypeEquiv (fun P => by
    rw [mem_avoid,source_contains_iff,source_contains_iff])

theorem source_count {k l : ℕ} (n : ℕ) (Q : Part k) (R : Part l) :
    sourceAvoidCount n (partitionEquiv k Q) (partitionEquiv l R) =
      (avoid Q R : Finset (Part n)).card := by
  rw [sourceAvoidCount,Nat.card_congr (sourceAvoidEquiv n Q R).symm,
    Nat.card_eq_fintype_card,Fintype.card_coe]

theorem source_bell (n : ℕ) : sourceBell n = bell n := by
  rw [sourceBell,Nat.card_congr (partitionEquiv n).symm,Nat.card_eq_fintype_card]
  rfl

noncomputable def sourceComplement {n : ℕ} (P : Setoid.Partitions (Fin n)) :
    Setoid.Partitions (Fin n) :=
  partitionEquiv n (reverse ((partitionEquiv n).symm P))

@[simp] theorem sourceComplement_apply {n : ℕ} (P : Part n) :
    sourceComplement (partitionEquiv n P) = partitionEquiv n (reverse P) := by
  simp [sourceComplement]

theorem sourceComplement_relation {n : ℕ} (P : Setoid.Partitions (Fin n)) (i j : Fin n) :
    (∃ C ∈ (sourceComplement P).toSet, i∈C ∧ j∈C) ↔
    (∃ C ∈ P.toSet, i.rev∈C ∧ j.rev∈C) := by
  obtain ⟨Q,rfl⟩ := (partitionEquiv n).surjective P
  rw [sourceComplement_apply,source_reverse]

def SourceWilf {k l k' l' : ℕ}
    (P : Setoid.Partitions (Fin k)) (Q : Setoid.Partitions (Fin l))
    (R : Setoid.Partitions (Fin k')) (S : Setoid.Partitions (Fin l')) : Prop :=
  ∀ n : ℕ, sourceAvoidCount n P Q = sourceAvoidCount n R S

theorem source_simultaneous {k l : ℕ}
    (P : Setoid.Partitions (Fin k)) (Q : Setoid.Partitions (Fin l)) :
    SourceWilf P Q (sourceComplement P) (sourceComplement Q) := by
  obtain ⟨p,rfl⟩ := (partitionEquiv k).surjective P
  obtain ⟨q,rfl⟩ := (partitionEquiv l).surjective Q
  intro n
  rw [sourceComplement_apply,sourceComplement_apply,source_count,source_count]
  exact simultaneous p q

noncomputable def pSource (d : ℕ) : Setoid.Partitions (Fin (d+1)) :=
  partitionEquiv _ (oneOut (top d))
noncomputable def qSource (d : ℕ) (hd : 3≤d) : Setoid.Partitions (Fin (d+1)) :=
  partitionEquiv _ (oneOut (penult d hd))
noncomputable def rSource (d : ℕ) (hd : 3≤d) : Setoid.Partitions (Fin (d+1)) :=
  partitionEquiv _ (oneOut (second d hd))

theorem source_qr {d : ℕ} (hd : 3≤d) :
    sourceComplement (qSource d hd) = rSource d hd := by
  simp [qSource,rSource,q_reverse_r hd]

/-- Every length at least four, both exact original counts in the literal
    set-of-blocks model, and the difference one. -/
theorem source_family {d : ℕ} (hd : 3≤d) :
    sourceComplement (qSource d hd) = rSource d hd ∧
    ¬sourceContains (qSource d hd) (pSource d) ∧
    ¬sourceContains (rSource d hd) (pSource d) ∧
    sourceAvoidCount (d+2) (pSource d) (qSource d hd) =
      sourceBell (d+2)-4*(d+1)-1 ∧
    sourceAvoidCount (d+2) (pSource d) (rSource d hd) =
      sourceBell (d+2)-4*(d+1)-2 ∧
    sourceAvoidCount (d+2) (pSource d) (qSource d hd) =
      sourceAvoidCount (d+2) (pSource d) (rSource d hd)+1 := by
  refine ⟨source_qr hd,?_⟩
  simp only [pSource,qSource,rSource,source_contains_iff,source_count,source_bell]
  have h := conjecture_hypotheses hd
  rw [q_reverse_r hd] at h
  exact ⟨h.1,h.2,(counts hd).1,(counts hd).2,counts_strict hd⟩

/-- Literal universal first clause of the 2018 conjecture. -/
def ConjectureOne : Prop :=
  ∀ (k l : ℕ) (P : Setoid.Partitions (Fin k)) (Q : Setoid.Partitions (Fin l)),
    k≤l → ¬sourceContains Q P → ¬sourceContains (sourceComplement Q) P →
      SourceWilf P Q P (sourceComplement Q)

/-- Literal second clause, weaker than simultaneous reversal. -/
def ConjectureTwo : Prop :=
  ∀ (k l : ℕ) (P : Setoid.Partitions (Fin k)) (Q : Setoid.Partitions (Fin l)),
    k≤l → ¬sourceContains Q P → sourceContains (sourceComplement Q) P →
      SourceWilf P Q (sourceComplement P) (sourceComplement Q)

theorem refute_conjecture_one : ¬ConjectureOne := by
  intro h
  have H := source_family (d:=3) (by decide)
  have he := h 4 4 (pSource 3) (qSource 3 (by decide)) (by decide) H.2.1
    (by rw [H.1]; exact H.2.2.1)
  have hh := he 5
  rw [H.1] at hh
  have hg : sourceAvoidCount 5 (pSource 3) (qSource 3 (by decide)) =
      sourceAvoidCount 5 (pSource 3) (rSource 3 (by decide))+1 := H.2.2.2.2.2
  exact (Nat.ne_of_lt (Nat.lt_succ_self _)) (hh.symm.trans hg)

theorem prove_conjecture_two : ConjectureTwo := by
  intro k l P Q _ _ _
  exact source_simultaneous P Q

end Christensen

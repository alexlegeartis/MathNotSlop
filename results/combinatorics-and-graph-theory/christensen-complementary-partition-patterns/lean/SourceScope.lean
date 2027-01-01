import Reflection
import Mathlib.Data.Setoid.Partition

open Finset Function
namespace Christensen

/-- The canonical representatives give exactly the equivalence classes of a
    set partition; no multiplicities from different label choices. -/
def asSetoid {n : ℕ} (P : Part n) : Setoid (Fin n) :=
  ⟨Same P,⟨same_refl P,@same_symm _ P,@same_trans _ P⟩⟩

noncomputable def ofSetoid {n : ℕ} (S : Setoid (Fin n)) : Part n := by
  classical
  exact fromLabel (fun i => Quotient.mk S i)

theorem ofSetoid_same {n : ℕ} (S : Setoid (Fin n)) (i j : Fin n) :
    Same (ofSetoid S) i j ↔ S i j := by
  classical
  change Same (fromLabel (fun i => Quotient.mk S i)) i j ↔ S i j
  rw [fromLabel_same]
  exact ⟨Quotient.exact,Quotient.sound⟩

noncomputable def partSetoidEquiv (n : ℕ) : Part n ≃ Setoid (Fin n) where
  toFun := asSetoid
  invFun := ofSetoid
  left_inv P := part_ext (fun i j => ofSetoid_same (asSetoid P) i j)
  right_inv S := Setoid.ext (fun i j => ofSetoid_same S i j)

/-- Actual unordered set of nonempty blocks covering the whole Fin n,
    with unique membership, as used in the original definition. -/
noncomputable def setoidPartitionEquiv (n : ℕ) :
    Setoid (Fin n) ≃ Setoid.Partitions (Fin n) where
  toFun S := ⟨S.classes,Setoid.isPartition_classes S⟩
  invFun P := Setoid.mkClasses P.toSet P.isPartition.2
  left_inv := Setoid.mkClasses_classes
  right_inv P := Subtype.ext (Setoid.classes_mkClasses P.toSet P.isPartition)

noncomputable def partitionEquiv (n : ℕ) : Part n ≃ Setoid.Partitions (Fin n) :=
  (partSetoidEquiv n).trans (setoidPartitionEquiv n)

/-- Sharing a block is exactly equality of minimum representatives. -/
theorem source_same {n : ℕ} (P : Part n) (i j : Fin n) :
    Same P i j ↔ ∃ C ∈ (partitionEquiv n P).toSet, i∈C ∧ j∈C :=
  (Setoid.rel_iff_exists_classes (asSetoid P))

def sourceContains {k n : ℕ} (P : Setoid.Partitions (Fin n))
    (Q : Setoid.Partitions (Fin k)) : Prop :=
  ∃ e : Fin k→Fin n, StrictMono e ∧ ∀ i j,
    (∃ C ∈ P.toSet, e i∈C ∧ e j∈C) ↔ (∃ C ∈ Q.toSet, i∈C ∧ j∈C)

/-- A subpartition standardized in increasing order exactly matches the
    source's relation of sharing a block. -/
theorem source_contains_iff {k n : ℕ} (P : Part n) (Q : Part k) :
    sourceContains (partitionEquiv n P) (partitionEquiv k Q) ↔ Contains P Q := by
  unfold sourceContains Contains
  simp only [← source_same]

/-- Reflection on literal blocks, equivalently on their sharing relation. -/
theorem source_reverse {n : ℕ} (P : Part n) (i j : Fin n) :
    (∃ C ∈ (partitionEquiv n (reverse P)).toSet, i∈C ∧ j∈C) ↔
    (∃ C ∈ (partitionEquiv n P).toSet, i.rev∈C ∧ j.rev∈C) := by
  rw [← source_same,← source_same,reverse_same]

/-- Words used in the paper. These are literal RG labels after shifting
    the one-outlier indicator by one, and their singleton has positive
    zero-based index (hence canonical block 1 comes first). -/
def word {n : ℕ} (a : Fin n) (i : Fin n) : ℕ :=
  if i=a then 2 else 1

theorem word_partition {n : ℕ} (a : Fin n) : fromLabel (word a) = oneOut a := by
  apply part_ext
  intro i j
  rw [fromLabel_same,same_one]
  by_cases hi : i=a <;> by_cases hj : j=a <;> simp [word,hi,hj]

theorem paper_word_indices {d : ℕ} (hd : 3≤d) :
    (top d).val=d ∧ (penult d hd).val=d-1 ∧ (second d hd).val=1 ∧
    0<(top d).val ∧ 0<(penult d hd).val ∧ 0<(second d hd).val := by
  simp [top,penult,second]; omega

end Christensen

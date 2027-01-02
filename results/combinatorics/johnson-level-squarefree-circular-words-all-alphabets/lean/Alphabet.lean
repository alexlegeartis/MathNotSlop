import Result
import Mathlib.Data.Fintype.EquivFin

noncomputable section
namespace Johnson

-- Both properties are invariant under choice of representative of the necklace.
theorem csf_rotate {α : Type*} (w : List α) (i : ℕ) (h : CSF w) :
    CSF (w.rotate i) := by
  apply (csf_iff_rotations _).2
  intro j u hu
  rw [List.rotate_rotate]
  exact (csf_iff_rotations w).1 h (i+j) u hu

theorem level_rotate {α : Type*} [DecidableEq α] (w : List α) (i : ℕ) (h : Level w) :
    Level (w.rotate i) := by
  intro a b
  rw [(List.rotate_perm w i).count_eq a,(List.rotate_perm w i).count_eq b]
  exact h a b

-- The canonical alphabet Fin k may be transported to ANY actual finite alphabet.
theorem all_finite_alphabets (T : TernaryExistence) (α : Type*) [Fintype α]
    [DecidableEq α] (n : ℕ) (hk : 3≤Fintype.card α) (hn : 18≤n) :
    ∃ w : List α,w.length=n ∧ Level w ∧ CSF w := by
  obtain ⟨v,hvlen,hvlev,hvSF⟩ := all_alphabets T (Fintype.card α) n hk hn
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  refine ⟨v.map e,by simpa using hvlen,?_,csf_equiv e hvSF⟩
  intro a b
  rw [count_transfer,count_transfer]
  exact hvlev (e.symm a) (e.symm b)

theorem johnson_for_every_alphabet (T : TernaryExistence) (α : Type*) [Fintype α]
    [DecidableEq α] (n : ℕ) (hk : 3≤Fintype.card α) (hn : 18<n) :
    ∃ w : List α,w.length=n ∧ Level w ∧ CSF w :=
  all_finite_alphabets T α n hk (by omega)

end Johnson

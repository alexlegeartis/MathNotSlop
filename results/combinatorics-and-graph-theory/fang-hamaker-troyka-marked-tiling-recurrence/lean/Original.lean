import Colors
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic

namespace FHT
open Finset
noncomputable section

/-- Literal symmetric-group involutions, equivalent to involutive functions. -/
abbrev InvolutivePerm (n : ℕ) :=
  {p : Equiv.Perm (Fin n) // Function.Involutive p}

def involEquivPerm (n : ℕ) : Inv n ≃ InvolutivePerm n where
  toFun p := ⟨asPermutation p,p.2⟩
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Equiv.ext (fun _ => rfl))

abbrev AvoidingInv (n : ℕ) := {p : Inv n // IAvoid132 p}
abbrev AvoidingPerm (n : ℕ) :=
  {p : InvolutivePerm n // IAvoid132 ((involEquivPerm n).symm p)}

noncomputable instance (n : ℕ) : Fintype (AvoidingInv n) := by
  classical
  exact Fintype.ofFinite _
noncomputable instance (n : ℕ) : Fintype (AvoidingPerm n) := by
  classical
  exact Fintype.ofFinite _

/-- Full tiling ↔ actual 132-avoiding involution bijection, not just
a numerical identity. -/
def tilingAvoidEquiv (n : ℕ) : Tiling n ≃ AvoidingInv n :=
  (tilingStructuredEquiv n).trans (Equiv.subtypeEquivRight
    (fun p => (avoids_iff_prefix p).symm))

def avoidingEquivPerm (n : ℕ) : AvoidingInv n ≃ AvoidingPerm n :=
  (involEquivPerm n).subtypeEquiv (fun _ => by simp)

def tilingAvoidPermEquiv (n : ℕ) : Tiling n ≃ AvoidingPerm n :=
  (tilingAvoidEquiv n).trans (avoidingEquivPerm n)

/-- The cardinality of the source's avoidance class, in the symmetric group. -/
def originalA (n : ℕ) : ℕ := Fintype.card (AvoidingPerm n)

theorem original_count_eq (n : ℕ) : originalA n = a n :=
  Fintype.card_congr (tilingAvoidPermEquiv n).symm

/-- The requested recurrence, equation (4.2) of the preprint and equation
(3) of the published version. -/
theorem original_recurrence (n : ℕ) (hn : 3≤n) :
    2*originalA n = 3*originalA (n-1)+(n-1)*originalA (n-2) -
      (n-1)*originalA (n-3) := by
  simpa only [original_count_eq] using marked_recurrence n hn

theorem original_recurrence_balanced (m : ℕ) :
    2*originalA (m+3)+(m+2)*originalA m =
      3*originalA (m+2)+(m+2)*originalA (m+1) := by
  simpa only [original_count_eq] using marked_recurrence_balanced m

theorem original_recurrence_int (n : ℕ) (hn : 3≤n) :
    2*(originalA n : ℤ) =
      3*(originalA (n-1) : ℤ)+(n-1 : ℤ)*(originalA (n-2) : ℤ) -
      (n-1 : ℤ)*(originalA (n-3) : ℤ) := by
  have h := original_recurrence_balanced (n-3)
  rw [show n-3+3=n by omega, show n-3+2=n-1 by omega,show n-3+1=n-2 by omega] at h
  have H : 2*(originalA n : ℤ) + ((n-1 : ℕ) : ℤ)*(originalA (n-3) : ℤ) =
      3*(originalA (n-1) : ℤ) + ((n-1 : ℕ) : ℤ)*(originalA (n-2) : ℤ) := by
    exact_mod_cast h
  simp only [Nat.cast_sub (show 1≤n by omega), Nat.cast_one] at H
  omega

theorem original_initials : originalA 0=1 ∧ originalA 1=1 ∧ originalA 2=2 := by
  simp only [original_count_eq,a_zero,a_one,a_two,and_self]

/-- Every transposition has a unique smaller endpoint, so k in the prefix
criterion is exactly the number of transpositions. -/
abbrev TwoCycles {n : ℕ} (p : Inv n) :=
  {ij : Fin n × Fin n // ij.1 < ij.2 ∧ p.1 ij.1=ij.2}

abbrev SmallerEndpoints {n : ℕ} (p : Inv n) :=
  {i : Fin n // i<p.1 i}

def cyclesEquivEndpoints {n : ℕ} (p : Inv n) :
    TwoCycles p ≃ SmallerEndpoints p where
  toFun ij := ⟨ij.1.1,by rw [ij.2.2]; exact ij.2.1⟩
  invFun i := ⟨(i.1,p.1 i.1),i.2,rfl⟩
  left_inv ij := Subtype.ext (Prod.ext rfl ij.2.2)
  right_inv _ := rfl

theorem prefix_cycle_count {n : ℕ} (p : Inv n) (k : Fin (n+1)) (h : PrefixAt k p) :
    Fintype.card (TwoCycles p) = k.val := by
  rw [Fintype.card_congr (cyclesEquivEndpoints p),Fintype.card_subtype]
  have hs : (univ.filter fun i : Fin n => i<p.1 i) =
      univ.filter (fun i : Fin n => i.val<k.val) := by ext i; simp [h i]
  rw [hs,Fin.card_filter_val_lt]
  exact Nat.min_eq_right (Nat.le_of_lt_succ k.isLt)

/-- The classical explicit enumeration, not used to derive the recurrence.
The summand counts embeddings of the k left endpoints into the n-k tail. -/
theorem original_explicit_sum (n : ℕ) :
    originalA n = ∑ k ∈ range (n/2+1), (n-k).choose k * k.factorial := by
  have h := Fintype.card_congr (tilingPairEquiv n)
  have hfull : originalA n = ∑ k ∈ range (n+1), (n-k).choose k*k.factorial := by
    rw [original_count_eq,a,h,Fintype.card_sigma]
    simp only [Fintype.card_embedding_eq,Fintype.card_fin,Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ = ∑ k ∈ range (n+1), k.factorial*(n-k).choose k :=
        Fin.sum_univ_eq_sum_range (fun k => k.factorial*(n-k).choose k) (n+1)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        exact Nat.mul_comm _ _
  rw [hfull]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk hnot
  have hk' : n-k<k := by
    simp only [Finset.mem_range] at hk hnot
    omega
  rw [Nat.choose_eq_zero_of_lt hk',zero_mul]

end
end FHT

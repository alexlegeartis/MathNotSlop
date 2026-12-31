import AffineDet
import Supremum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
namespace BBN
open Matrix Finset
open scoped BigOperators

variable {Y : Type*}

noncomputable def simplexBoundary (d : Nat) (s : Fin (d+1)→Y) : (Fin d→Y)→₀ ℝ :=
    ∑ i : Fin (d+1), Finsupp.single (s ∘ i.succAbove) ((-1:ℝ)^(i:Nat))

noncomputable def chainBoundary {I : Type*} [Fintype I] (d : Nat)
    (τ : I→Fin (d+1)→Y) (a : I→ℝ) : (Fin d→Y)→₀ ℝ :=
    ∑ i, a i • simplexBoundary d (τ i)

noncomputable def faceCochain (d : Nat) (f : Y→ED d) : ((Fin d→Y)→₀ ℝ)→ₗ[ℝ]ℝ :=
    Finsupp.linearCombination ℝ (fun t=>faceDet (f ∘ t))

theorem faceCochain_simplex (d : Nat) (f : Y→ED d) (s : Fin (d+1)→Y) :
    faceCochain d f (simplexBoundary d s) = (affMatrix (f ∘ s)).det := by
  rw [affine_boundary]
  simp [faceCochain,simplexBoundary,Finsupp.linearCombination_single,smul_eq_mul,Function.comp_assoc]

theorem real_chain_identity {I : Type*} [Fintype I] (d : Nat) (f : Y→ED d)
    (τ : I→Fin (d+1)→Y) (a : I→ℝ) (s : Fin (d+1)→Y)
    (h : chainBoundary d τ a=simplexBoundary d s) :
    (affMatrix (f ∘ s)).det=∑ i,a i*(affMatrix (f ∘ τ i)).det := by
  have H := congrArg (faceCochain d f) h
  rw [faceCochain_simplex] at H
  simpa [chainBoundary,map_sum,map_smul,faceCochain_simplex,smul_eq_mul] using H.symm

variable [PseudoMetricSpace Y]

theorem ambient_strong_chain {I : Type*} [Fintype I] (d : Nat) (hd : 0<d)
    (τ : I→Fin (d+1)→Y) (a : I→ℝ) (s : Fin (d+1)→Y)
    (h : chainBoundary d τ a=simplexBoundary d s) :
    AV d s≤∑ i,|a i| *AV d (τ i) := by
  apply AV_le
  intro f hf
  have H := real_chain_identity d f τ a s h
  calc
    volume (f ∘ s) = |∑ i,a i*(affMatrix (f ∘ τ i)).det|/(Nat.factorial d:ℝ) := by rw [volume_affine,H]
    _ ≤ (∑ i,|a i*(affMatrix (f ∘ τ i)).det|)/(Nat.factorial d:ℝ) :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (factorial_pos d).le
    _ = ∑ i,|a i| *volume (f ∘ τ i) := by simp_rw [abs_mul,volume_affine,←mul_div_assoc]; rw [sum_div]
    _ ≤ _ := sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (volume_le_AV d hd _ f hf) (abs_nonneg _))

theorem AV_perm (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) (σ : Equiv.Perm (Fin (d+1))) :
    AV d (s ∘ σ)=AV d s := by
  apply le_antisymm
  · apply AV_le
    intro f hf
    rw [←Function.comp_assoc,volume_perm]
    exact volume_le_AV d hd s f hf
  · apply AV_le
    intro f hf
    have H := volume_le_AV d hd (s ∘ σ) f hf
    rw [←Function.comp_assoc,volume_perm] at H
    exact H

theorem AV_repeat (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) (i j : Fin (d+1))
    (hij : i≠j) (h : s i=s j) : AV d s=0 := by
  apply le_antisymm _ (AV_nonneg d hd s)
  apply AV_le
  intro f hf
  rw [volume_repeat _ i j hij (congrArg f h)]

#print axioms ambient_strong_chain
#print axioms AV_perm
#print axioms AV_repeat
end BBN

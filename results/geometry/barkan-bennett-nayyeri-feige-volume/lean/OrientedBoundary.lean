import Chains
import GeneralMetric
import HilbertTarget
namespace BBN
open Matrix Finset
open scoped BigOperators

variable {Y : Type*}

def AltFace (d : Nat) (φ : (Fin d→Y)→ℝ) : Prop :=
  (∀ t (σ : Equiv.Perm (Fin d)), φ (t ∘ σ)=((Equiv.Perm.sign σ:ℤ):ℝ)*φ t) ∧
  (∀ t i j, i≠j → t i=t j → φ t=0)

-- Equality of boundaries in the oriented simplicial-chain quotient, tested
-- against arbitrary real alternating cochains, allowing arbitrary orientations.
def SameOrientedBoundary {I : Type*} [Fintype I] (d : Nat)
    (τ : I→Fin (d+1)→Y) (a : I→ℝ) (s : Fin (d+1)→Y) : Prop :=
  ∀ φ : (Fin d→Y)→ℝ, AltFace d φ →
    (∑ i, a i*(∑ j : Fin (d+1),(-1:ℝ)^(j:Nat)*φ (τ i ∘ j.succAbove))) =
      ∑ j : Fin (d+1),(-1:ℝ)^(j:Nat)*φ (s ∘ j.succAbove)

theorem faceDet_alternating (d : Nat) (f : Y→ED d) : AltFace d (fun t=>faceDet (f ∘ t)) := by
  constructor
  · intro t σ
    unfold faceDet
    have H : (Matrix.of fun i j=>f ((t ∘ σ) j) i)=
        (Matrix.of fun i j=>f (t j) i).submatrix id σ := rfl
    change (Matrix.of fun i j=>f ((t ∘ σ) j) i).det = _ * (Matrix.of fun i j=>f (t j) i).det
    rw [H,Matrix.det_permute']
  · intro t i j hij he
    unfold faceDet
    exact Matrix.det_zero_of_column_eq hij (by intro k; simp [he])

theorem ordered_boundary_implies_oriented {I : Type*} [Fintype I] (d : Nat)
    (τ : I→Fin (d+1)→Y) (a : I→ℝ) (s : Fin (d+1)→Y)
    (H : chainBoundary d τ a=simplexBoundary d s) :
    SameOrientedBoundary d τ a s := by
  intro φ hφ
  have H' := congrArg (Finsupp.linearCombination ℝ φ) H
  simpa [chainBoundary,simplexBoundary,map_sum,map_smul,Finsupp.linearCombination_single,smul_eq_mul] using H'

theorem oriented_chain_identity {I : Type*} [Fintype I] (d : Nat) (f : Y→ED d)
    (τ : I→Fin (d+1)→Y) (a : I→ℝ) (s : Fin (d+1)→Y)
    (H : SameOrientedBoundary d τ a s) :
    (affMatrix (f ∘ s)).det=∑ i,a i*(affMatrix (f ∘ τ i)).det := by
  have h := H (fun t=>faceDet (f ∘ t)) (faceDet_alternating d f)
  calc
    _ = ∑ j:Fin (d+1),(-1:ℝ)^(j:Nat)*faceDet (f ∘ (s ∘ j.succAbove)) := affine_boundary (f ∘ s)
    _ = ∑ i,a i*(∑ j:Fin (d+1),(-1:ℝ)^(j:Nat)*faceDet (f ∘ (τ i ∘ j.succAbove))) := h.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [affine_boundary (f ∘ τ i)]
      rfl

variable [MetricSpace Y]

theorem ambient_strong_oriented {I : Type*} [Fintype I] (d : Nat) (hd : 0<d)
    (τ : I→Fin (d+1)→Y) (a : I→ℝ) (s : Fin (d+1)→Y)
    (h : SameOrientedBoundary d τ a s) :
    AV d s≤∑ i, |a i| * AV d (τ i) := by
  apply AV_le
  intro f hf
  have H := oriented_chain_identity d f τ a s h
  calc
    volume (f ∘ s) = |∑ i,a i*(affMatrix (f ∘ τ i)).det|/(Nat.factorial d:ℝ) := by rw [volume_affine,H]
    _ ≤ (∑ i, |a i*(affMatrix (f ∘ τ i)).det|)/(Nat.factorial d:ℝ) :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (factorial_pos d).le
    _ = ∑ i, |a i| * volume (f ∘ τ i) := by simp_rw [abs_mul,volume_affine,←mul_div_assoc]; rw [sum_div]
    _ ≤ _ := sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (volume_le_AV d hd _ f hf) (abs_nonneg _))

def IsStrongOriented (d : Nat) (V : (Fin (d+1)→Y)→ℝ) : Prop :=
    (∀ s, 0≤V s) ∧
    (∀ s, V s=0 ↔ ¬Function.Injective s) ∧
    (∀ s (σ : Equiv.Perm (Fin (d+1))), V (s ∘ σ)=V s) ∧
    (∀ (m : Nat) (τ : Fin m→Fin (d+1)→Y) (a : Fin m→ℝ) (s : Fin (d+1)→Y),
      SameOrientedBoundary d τ a s → V s≤∑ i, |a i| * V (τ i))

theorem source_ambient_isStrong [Fintype Y] (d : Nat) (hd : 0<d) :
    IsStrongOriented d (L2AV (Y:=Y) d) := by
  have H : L2AV (Y:=Y) d=AV (Y:=Y) d := funext (L2AV_eq d hd)
  rw [H]
  exact ⟨AV_nonneg d hd,AV_eq_zero_iff d hd,AV_perm d hd,
    fun m τ a s h=>ambient_strong_oriented d hd τ a s h⟩

#print axioms ambient_strong_oriented
#print axioms source_ambient_isStrong
end BBN

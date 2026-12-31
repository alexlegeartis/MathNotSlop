import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
namespace BBN
open Matrix Finset
open scoped RealInnerProductSpace BigOperators

abbrev ED (d : Nat) := EuclideanSpace ℝ (Fin d)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def edges {d : Nat} (p : Fin (d+1)→E) : Fin d→E := fun i=>p i.succ-p 0

noncomputable def rawVolume {d : Nat} (p : Fin (d+1)→E) : ℝ :=
    Real.sqrt (Matrix.gram ℝ (edges p)).det

noncomputable def volume {d : Nat} (p : Fin (d+1)→E) : ℝ :=
    rawVolume p / (Nat.factorial d : ℝ)

theorem factorial_pos (d : Nat) : 0<(Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d

theorem raw_nonneg {d : Nat} (p : Fin (d+1)→E) : 0≤rawVolume p := Real.sqrt_nonneg _

theorem volume_nonneg {d : Nat} (p : Fin (d+1)→E) : 0≤volume p :=
  div_nonneg (raw_nonneg p) (le_of_lt (factorial_pos d))

theorem gram_det_nonneg {d : Nat} (p : Fin (d+1)→E) :
    0≤(Matrix.gram ℝ (edges p)).det := (Matrix.posSemidef_gram ℝ (edges p)).det_nonneg

theorem raw_sq {d : Nat} (p : Fin (d+1)→E) :
    rawVolume p^2=(Matrix.gram ℝ (edges p)).det := Real.sq_sqrt (gram_det_nonneg p)

theorem volume_sq {d : Nat} (p : Fin (d+1)→E) :
    volume p^2=(Matrix.gram ℝ (edges p)).det/(Nat.factorial d : ℝ)^2 := by rw [volume,div_pow,raw_sq]

theorem raw_eq_of_gram_eq {d : Nat} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : Fin (d+1)→E) (q : Fin (d+1)→F) (h : Matrix.gram ℝ (edges p)=Matrix.gram ℝ (edges q)) :
    rawVolume p=rawVolume q := by unfold rawVolume; rw [h]

theorem volume_eq_of_gram_eq {d : Nat} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : Fin (d+1)→E) (q : Fin (d+1)→F) (h : Matrix.gram ℝ (edges p)=Matrix.gram ℝ (edges q)) :
    volume p=volume q := by unfold volume; rw [raw_eq_of_gram_eq p q h]

theorem volume_translate {d : Nat} (p : Fin (d+1)→E) (a : E) :
    volume (fun i=>p i-a)=volume p := by
  apply volume_eq_of_gram_eq
  congr 1
  funext i
  simp only [edges]
  abel

theorem volume_smul {d : Nat} (p : Fin (d+1)→E) (a : ℝ) (ha : 0≤a) :
    volume (fun i=>a • p i)=a^d*volume p := by
  have H : Matrix.gram ℝ (edges (fun i=>a • p i)) = a^2 • Matrix.gram ℝ (edges p) := by
    ext i j
    simp only [Matrix.gram_apply,edges,←smul_sub,real_inner_smul_left,real_inner_smul_right,
      Matrix.smul_apply,smul_eq_mul]
    ring
  have h := raw_sq (fun i=>a • p i)
  rw [H,Matrix.det_smul,Fintype.card_fin] at h
  have e : rawVolume (fun i=>a • p i)=a^d*rawVolume p := by
    apply (sq_eq_sq₀ (raw_nonneg _) (mul_nonneg (pow_nonneg ha _) (raw_nonneg _))).mp
    rw [h,mul_pow,raw_sq,←pow_mul,←pow_mul]
    rw [Nat.mul_comm 2 d]
  rw [volume,e,volume]
  ring

theorem volume_const (d : Nat) (hd : 0<d) (a : E) :
    volume (fun _ : Fin (d+1)=>a)=0 := by
  have H : edges (fun _ : Fin (d+1)=>a)=0 := by funext i; simp [edges]
  haveI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  simp [volume,rawVolume,H]

def Contract {Y : Type*} [PseudoMetricSpace Y] {F : Type*} [PseudoMetricSpace F] (f : Y→F) : Prop :=
    ∀ x y, dist (f x) (f y)≤dist x y

theorem contract_const {Y F : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace F] (a : F) :
    Contract (fun _ : Y=>a) := fun x y=>by simp

#print axioms volume_smul
end BBN

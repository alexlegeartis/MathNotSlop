import DiskBound
import RealBounds
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach

open Set Metric
namespace BK
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def B (X : Type*) [NormedAddCommGroup X] : Set X := ball 0 1
@[simp] lemma mem_B {x : X} : x ∈ B X ↔ ‖x‖ < 1 := mem_ball_zero_iff
@[simp] lemma zero_B : (0 : X) ∈ B X := by simp

lemma disk_mem {z : ℂ} : inDisk z ↔ z ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.symm
@[simp] lemma zero_disk : inDisk 0 := by simp [inDisk]

def DiskMap (f : ℂ → X) : Prop := DifferentiableOn ℂ f (B ℂ) ∧ MapsTo f (B ℂ) (B X)
def ScalarMap (ψ : X → ℂ) : Prop := DifferentiableOn ℂ ψ (B X) ∧ MapsTo ψ (B X) (B ℂ)

def diskDist (z w : ℂ) : ℝ := Real.artanh (pseudo z w)
lemma diskDist_symm (z w : ℂ) : diskDist z w = diskDist w z := by rw [diskDist,diskDist,pseudo_symm]
lemma diskDist_nonneg (z w : ℂ) : 0 ≤ diskDist z w := Real.artanh_nonneg (pseudo_nonneg z w)
@[simp] lemma diskDist_zero (z : ℂ) : diskDist 0 z = Real.artanh ‖z‖ := by rw [diskDist,pseudo_symm,pseudo_zero]
@[simp] lemma diskDist_self (z : ℂ) : diskDist z z = 0 := by simp [diskDist]

/-- Finite disk chains. The binary constructor concatenates two finite
chains, so this is the usual infimum of finite sums of disk distances.
Each edge uses two arbitrary parameters of an actual holomorphic disk. -/
inductive Chain : X → X → ℝ → Prop
  | nil (x : X) (hx : x ∈ B X) : Chain x x 0
  | edge (f : ℂ → X) (hf : DiskMap f) (a b : ℂ) (ha : inDisk a) (hb : inDisk b) :
      Chain (f a) (f b) (diskDist a b)
  | trans {x y z : X} {c d : ℝ} : Chain x y c → Chain y z d → Chain x z (c+d)

def costs (x y : X) : Set ℝ := {c | Chain x y c}
def kob (x y : X) : ℝ := sInf (costs x y)
lemma chain_nonneg {x y : X} {c : ℝ} (h : Chain x y c) : 0 ≤ c := by
  induction h with
  | nil => exact le_rfl
  | edge f hf a b ha hb => exact diskDist_nonneg a b
  | trans h₁ h₂ ih₁ ih₂ => exact add_nonneg ih₁ ih₂
lemma chain_rev {x y : X} {c : ℝ} (h : Chain x y c) : Chain y x c := by
  induction h with
  | nil p hp => exact Chain.nil p hp
  | edge f hf a b ha hb => rw [diskDist_symm]; exact Chain.edge f hf b a hb ha
  | trans h₁ h₂ ih₁ ih₂ => rw [add_comm]; exact Chain.trans ih₂ ih₁
lemma costs_bdd (x y : X) : BddBelow (costs x y) := ⟨0,fun _ h => chain_nonneg h⟩
lemma kob_le_chain {x y : X} {c : ℝ} (h : Chain x y c) : kob x y ≤ c := csInf_le (costs_bdd x y) h
lemma kob_nonneg {x y : X} (h : (costs x y).Nonempty) : 0 ≤ kob x y := le_csInf h (fun _ hc => chain_nonneg hc)
lemma kob_symm (x y : X) : kob x y = kob y x := by
  unfold kob
  congr 1
  ext c
  exact ⟨chain_rev,chain_rev⟩
lemma kob_self {x : X} (hx : x ∈ B X) : kob x x = 0 :=
  le_antisymm (kob_le_chain (Chain.nil x hx)) (kob_nonneg ⟨0,Chain.nil x hx⟩)

/-- Normalized Carathéodory tests, with actual holomorphic scalar maps. -/
def tests (x y : X) : Set ℝ := {c | ∃ ψ : X → ℂ, ScalarMap ψ ∧ ψ x = 0 ∧ c = Real.artanh ‖ψ y‖}
def cara (x y : X) : ℝ := sSup (tests x y)

/-- The complex topological bidual embedding is onto. -/
def Reflexive (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ∀ F : StrongDual ℂ (StrongDual ℂ X), ∃ x : X, ∀ φ : StrongDual ℂ X, F φ = φ x

/-- Only the established two-point attainment statements of Dineen–Timoney–Vigué:
normalized geodesic disks (1985 Th.4.3(i), Th.2.5) and normalized scalar
Carathéodory extremals (Lemma1.3 and Th.2.5). No assertion about midpoint
or uniform convexity is part of this theorem input. -/
def DTV (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  (∀ x ∈ B X, ∀ y ∈ B X, ∃ f : ℂ → X,
      DiskMap f ∧ f 0 = x ∧ f (↑(Real.tanh (kob x y))) = y) ∧
  (∀ x ∈ B X, ∀ y ∈ B X, ∃ ψ : X → ℂ,
      ScalarMap ψ ∧ ψ x = 0 ∧ Real.artanh ‖ψ y‖ = kob x y)

lemma tanh_mem_disk (r : ℝ) : inDisk (↑(Real.tanh r) : ℂ) := by
  simp only [inDisk,Complex.norm_real,Real.norm_eq_abs]
  exact Real.abs_tanh_lt_one r

lemma attained_chain (hD : DTV X) {x y : X} (hx : x ∈ B X) (hy : y ∈ B X) : Chain x y (kob x y) := by
  obtain ⟨f,hf,h0,hr⟩ := hD.1 x hx y hy
  have he := Chain.edge f hf 0 (↑(Real.tanh (kob x y))) zero_disk (tanh_mem_disk _)
  rw [h0,hr] at he
  have hn := kob_nonneg (show (costs x y).Nonempty from ⟨_,he⟩)
  simpa only [diskDist_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tanh_nonneg hn),Real.artanh_tanh] using he

lemma kob_nonneg_of_mem (hD : DTV X) {x y : X} (hx : x ∈ B X) (hy : y ∈ B X) : 0 ≤ kob x y :=
  chain_nonneg (attained_chain hD hx hy)
lemma kob_triangle (hD : DTV X) {x y z : X} (hx : x ∈ B X) (hy : y ∈ B X) (hz : z ∈ B X) :
    kob x z ≤ kob x y + kob y z :=
  kob_le_chain (Chain.trans (attained_chain hD hx hy) (attained_chain hD hy hz))

#print axioms kob_triangle
#print axioms attained_chain
end
end BK

import Result
import Mathlib.LinearAlgebra.AffineSpace.Combination
open Finset Set Filter MeasureTheory
noncomputable section
namespace StochSep
variable {E P : Type*} {Ω : Type*} [AddCommGroup E] [Module ℝ E] [AddTorsor E P] [MeasurableSpace Ω]

def affCenter {ι : Type*} [Fintype ι] (o : P) (t : ι→P) (a : ι→ℝ) : P :=
  (∑ i,a i • (t i -ᵥ o)) +ᵥ o

theorem affCenter_independent {ι : Type*} [Fintype ι] (o p : P) (t : ι→P) (a : ι→ℝ)
    (h : ∑ i,a i=1) : affCenter o t a=affCenter p t a := by
  simpa only [affCenter,Finset.weightedVSubOfPoint_apply] using
    Finset.weightedVSubOfPoint_vadd_eq_of_sum_eq_one Finset.univ a t h o p

def AffConvex (o : P) (D : Set P) : Prop :=
  ∀ x∈D, ∀ y∈D, ∀ a b : ℝ, 0≤a → 0≤b → a+b=1 →
    (a • (x-ᵥo)+b • (y-ᵥo))+ᵥo ∈ D

def AffConvexProc (μ : Measure Ω) (o : P) (D : Set P) (Z : P→Ω→ℝ) : Prop :=
  ∀ x∈D, ∀ y∈D, ∀ a b : ℝ, 0≤a → 0≤b → a+b=1 →
    ∀ᵐ w ∂μ,Z ((a • (x-ᵥo)+b • (y-ᵥo))+ᵥo) w≤a*Z x w+b*Z y w

def AffTupleTest (μ : Measure Ω) (o : P) (D : Set P) (k : ℕ) (X Y : P→Ω→ℝ) : Prop :=
  ∀ n : ℕ, n≤k → ∀ t : Fin n→P, ∀ a : Fin n→ℝ,
    (∀ i,t i∈D) → (∀ i,0≤a i) → (∑ i,a i=1) →
    ∀ᵐ w ∂μ,X (affCenter o t a) w≤∑ i,a i*Y (t i) w

def chart (o : P) (D : Set P) : Set E := {x | x+ᵥo∈D}
def pull (o : P) (Z : P→Ω→ℝ) (x : E) := Z (x+ᵥo)
def push (o : P) (Z : E→Ω→ℝ) (x : P) := Z (x-ᵥo)

theorem chart_convex {o : P} {D : Set P} (hD : AffConvex (E:=E) o D) :
    Convex ℝ (chart (E:=E) o D) := by
  intro x hx y hy a b ha hb h
  have H := hD (x+ᵥo) hx (y+ᵥo) hy a b ha hb h
  simpa only [chart,Set.mem_setOf_eq,vadd_vsub] using H

theorem pull_convex {μ : Measure Ω} {o : P} {D : Set P} {Z : P→Ω→ℝ}
    (hZ : AffConvexProc (E:=E) μ o D Z) :
    ConvexProc μ (chart (E:=E) o D) (pull o Z) := by
  intro x hx y hy a b ha hb h
  simpa only [pull,vadd_vsub] using hZ (x+ᵥo) hx (y+ᵥo) hy a b ha hb h

theorem push_convex {μ : Measure Ω} {o : P} {D : Set P} {Z : E→Ω→ℝ}
    (hZ : ConvexProc μ (chart o D) Z) :
    AffConvexProc (E:=E) μ o D (push o Z) := by
  intro x hx y hy a b ha hb h
  have hx' : (x-ᵥo) ∈ chart (E:=E) o D := by simpa [chart] using hx
  have hy' : (y-ᵥo) ∈ chart (E:=E) o D := by simpa [chart] using hy
  simpa only [push,vadd_vsub] using hZ (x-ᵥo) hx' (y-ᵥo) hy' a b ha hb h

theorem affTest_iff {μ : Measure Ω} {o : P} {D : Set P} {X Y : P→Ω→ℝ} {k : ℕ} :
    AffTupleTest (E:=E) μ o D k X Y ↔ TupleTest μ (chart (E:=E) o D) k (pull o X) (pull o Y) := by
  constructor
  · intro H n hn t a ht ha hs
    have H' := H n hn (fun i=>t i+ᵥo) a ht ha hs
    simpa only [affCenter,pull,vadd_vsub] using H'
  · intro H n hn t a ht ha hs
    have ht' : ∀ i,(t i-ᵥo)∈chart (E:=E) o D := by intro i; simpa [chart] using ht i
    have H' := H n hn (fun i=>t i-ᵥo) a ht' ha hs
    simpa only [affCenter,pull,vsub_vadd] using H'

theorem affine_separation [Module.Finite ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {o : P} {D : Set P} {X Y : P→Ω→ℝ} (hD : AffConvex (E:=E) o D)
    (hX : Process D X) (hY : Process D Y) :
    (∃ Z, Process D Z ∧ AffConvexProc (E:=E) μ o D Z ∧ Sandwich μ D X Y Z) ↔
      AffTupleTest (E:=E) μ o D (Module.finrank ℝ E+1) X Y := by
  have HX : Process (chart (E:=E) o D) (pull o X) := fun x hx=>hX _ hx
  have HY : Process (chart (E:=E) o D) (pull o Y) := fun x hx=>hY _ hx
  rw [affTest_iff,←full_tuple (chart_convex hD) HX HY]
  constructor
  · rintro ⟨Z,hZm,hC,hS⟩
    exact ⟨pull o Z,fun x hx=>hZm _ hx,pull_convex hC,fun x hx=>hS _ hx⟩
  · rintro ⟨Z,hZm,hC,hS⟩
    have H (x : P) (hx : x∈D) : (x-ᵥo) ∈ chart (E:=E) o D := by simpa [chart] using hx
    refine ⟨push o Z,fun x hx=>hZm _ (H x hx),push_convex hC,?_⟩
    intro x hx
    simpa only [push,pull,vsub_vadd] using hS (x-ᵥo) (H x hx)

end StochSep

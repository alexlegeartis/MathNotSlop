import Affine
import Strong
open Finset Set Filter MeasureTheory
noncomputable section
namespace StochSep
variable {E P Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddTorsor E P] [MeasurableSpace Ω]

def AffStrongProc (μ : Measure Ω) (o : P) (D : Set P) (C : Ω→ℝ) (Z : P→Ω→ℝ) : Prop :=
  ∀ x∈D, ∀ y∈D, ∀ a b : ℝ, 0≤a → 0≤b → a+b=1 →
    ∀ᵐ w ∂μ,Z ((a • (x-ᵥo)+b • (y-ᵥo))+ᵥo) w≤
      a*Z x w+b*Z y w-C w*a*b*‖(x-ᵥy : E)‖^2

def AffStrongTuple (μ : Measure Ω) (o : P) (D : Set P) (k : ℕ) (C : Ω→ℝ) (X Y : P→Ω→ℝ) : Prop :=
  ∀ n : ℕ, n≤k → ∀ t : Fin n→P, ∀ a : Fin n→ℝ,
    (∀ i,t i∈D) → (∀ i,0≤a i) → (∑ i,a i=1) →
    ∀ᵐ w ∂μ,X (affCenter o t a) w≤
      (∑ i,a i*Y (t i) w)-C w*(∑ i,a i*‖(t i-ᵥaffCenter o t a : E)‖^2)

theorem pull_strong {μ : Measure Ω} {o : P} {D : Set P} {C : Ω→ℝ} {Z : P→Ω→ℝ}
    (hZ : AffStrongProc (E:=E) μ o D C Z) :
    StrongConvexProc μ (chart (E:=E) o D) C (pull o Z) := by
  intro x hx y hy a b ha hb h
  have H := hZ (x+ᵥo) hx (y+ᵥo) hy a b ha hb h
  have hd : (x+ᵥo : P)-ᵥ(y+ᵥo) = x-y := by
    rw [←vsub_sub_vsub_cancel_right (x+ᵥo) (y+ᵥo) o]
    simp
  simpa only [pull,vadd_vsub,hd] using H

theorem push_strong {μ : Measure Ω} {o : P} {D : Set P} {C : Ω→ℝ} {Z : E→Ω→ℝ}
    (hZ : StrongConvexProc μ (chart o D) C Z) :
    AffStrongProc (E:=E) μ o D C (push o Z) := by
  intro x hx y hy a b ha hb h
  have hx' : (x-ᵥo) ∈ chart (E:=E) o D := by simpa [chart] using hx
  have hy' : (y-ᵥo) ∈ chart (E:=E) o D := by simpa [chart] using hy
  simpa only [push,vadd_vsub,vsub_sub_vsub_cancel_right] using hZ (x-ᵥo) hx' (y-ᵥo) hy' a b ha hb h

lemma chart_dist (o : P) (x y : E) : ((x+ᵥo : P)-ᵥ(y+ᵥo) : E)=x-y := by
  rw [←vsub_sub_vsub_cancel_right (x+ᵥo) (y+ᵥo) o]
  simp

theorem affStrongTest_iff {μ : Measure Ω} {o : P} {D : Set P} {X Y : P→Ω→ℝ} {k : ℕ} {C : Ω→ℝ} :
    AffStrongTuple (E:=E) μ o D k C X Y ↔
      StrongDistanceTuple μ (chart (E:=E) o D) k C (pull o X) (pull o Y) := by
  constructor
  · intro H n hn t a ht ha hs
    have H' := H n hn (fun i=>t i+ᵥo) a ht ha hs
    simpa only [affCenter,pull,vadd_vsub,chart_dist] using H'
  · intro H n hn t a ht ha hs
    have ht' : ∀ i,(t i-ᵥo)∈chart (E:=E) o D := by intro i; simpa [chart] using ht i
    have H' := H n hn (fun i=>t i-ᵥo) a ht' ha hs
    have hdist (i : Fin n) : (t i-ᵥaffCenter o t a : E)=
        (t i-ᵥo)-(∑ j,a j • (t j-ᵥo)) := by
      unfold affCenter
      rw [←vsub_sub_vsub_cancel_right (t i) _ o]
      simp
    filter_upwards [H'] with w hw
    simp only [hdist]
    simpa only [pull,vsub_vadd,affCenter] using hw

theorem affine_strong_separation [Module.Finite ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {o : P} {D : Set P} {X Y : P→Ω→ℝ} (hD : AffConvex (E:=E) o D)
    (hX : Process D X) (hY : Process D Y) {C : Ω→ℝ} (hC : Measurable C) :
    (∃ Z, Process D Z ∧ AffStrongProc (E:=E) μ o D C Z ∧ Sandwich μ D X Y Z) ↔
      AffStrongTuple (E:=E) μ o D (Module.finrank ℝ E+1) C X Y := by
  have HX : Process (chart (E:=E) o D) (pull o X) := fun x hx=>hX _ hx
  have HY : Process (chart (E:=E) o D) (pull o Y) := fun x hx=>hY _ hx
  rw [affStrongTest_iff,←strong_separation (chart_convex hD) HX HY hC]
  constructor
  · rintro ⟨Z,hZm,hC',hS⟩
    exact ⟨pull o Z,fun x hx=>hZm _ hx,pull_strong hC',fun x hx=>hS _ hx⟩
  · rintro ⟨Z,hZm,hC',hS⟩
    have H (x : P) (hx : x∈D) : (x-ᵥo) ∈ chart (E:=E) o D := by simpa [chart] using hx
    refine ⟨push o Z,fun x hx=>hZm _ (H x hx),push_strong hC',?_⟩
    intro x hx
    simpa only [push,pull,vsub_vadd] using hS (x-ᵥo) (H x hx)

end StochSep

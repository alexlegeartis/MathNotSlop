import Process
import EssSup
open Finset Set Filter MeasureTheory Finsupp
noncomputable section
namespace StochSep
variable {E : Type*} {Ω : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ω]

def Rep (D : Set E) (t : E) := {f : Weight E // Valid D f ∧ center f=t}

def family (D : Set E) (Y : E→Ω→ℝ) (t : E) (f : Rep D t) := avg Y f.val

def Envelope (μ : Measure Ω) (D : Set E) (Y Z : E→Ω→ℝ) : Prop :=
  ∀ t∈D, EssInf μ (family D Y t) (Z t)

def rep_single {D : Set E} {t : E} (ht : t∈D) : Rep D t :=
  ⟨Finsupp.single t 1,valid_single ht,center_single _⟩

theorem point_inf {μ : Measure Ω} [IsFiniteMeasure μ] {D : Set E} {X Y : E→Ω→ℝ}
    (hX : Process D X) (hY : Process D Y) (h : FullTest μ D X Y) {t : E} (ht : t∈D) :
    ∃ z, EssInf μ (family D Y t) z := by
  apply essInf_of_boundedSup (boundedSup μ (Rep D t)) (family D Y t)
      (fun f=>avg_measurable hY f.property.1) (rep_single ht) (X t) (hX t ht)
  intro f
  have H := h f.val f.property.1
  rwa [f.property.2] at H

theorem envelope_exists {μ : Measure Ω} [IsFiniteMeasure μ] {D : Set E} {X Y : E→Ω→ℝ}
    (hX : Process D X) (hY : Process D Y) (h : FullTest μ D X Y) :
    ∃ Z : E→Ω→ℝ, Process D Z ∧ Envelope μ D Y Z := by
  classical
  let Z : E→Ω→ℝ := fun t=>if ht : t∈D then Classical.choose (point_inf hX hY h ht) else 0
  have H (t : E) (ht : t∈D) : EssInf μ (family D Y t) (Z t) := by
    unfold Z
    rw [dif_pos ht]
    exact Classical.choose_spec (point_inf hX hY h ht)
  exact ⟨Z,fun t ht=>(H t ht).1,H⟩

theorem envelope_sandwich {μ : Measure Ω} {D : Set E} {X Y Z : E→Ω→ℝ}
    (hX : Process D X) (h : FullTest μ D X Y) (hE : Envelope μ D Y Z) :
    Sandwich μ D X Y Z := by
  intro t ht
  have hl := (hE t ht).2.2 (X t) (hX t ht) (fun f=>by
    have H := h f.val f.property.1
    rwa [f.property.2] at H)
  have hu := (hE t ht).2.1 (rep_single ht)
  filter_upwards [hl,hu] with w h₁ h₂
  exact ⟨h₁,by simpa [family,rep_single,avg_single] using h₂⟩

theorem envelope_convex {μ : Measure Ω} {D : Set E} {Y Z : E→Ω→ℝ}
    (hD : Convex ℝ D) (hY : Process D Y) (hE : Envelope μ D Y Z) :
    ConvexProc μ D Z := by
  intro x hx y hy a b ha hb hab
  by_cases ha0 : a=0
  · have hb1 : b=1 := by linarith
    simp [ha0,hb1]
  by_cases hb0 : b=0
  · have ha1 : a=1 := by linarith
    simp [hb0,ha1]
  have hap : 0<a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbp : 0<b := lt_of_le_of_ne hb (Ne.symm hb0)
  let t := a•x+b•y
  have ht : t∈D := hD hx hy ha hb hab
  have hAb : 1-a=b := by linarith
  have hA1 : a≤1 := by linarith
  have low (f : Rep D x) (g : Rep D y) :
      ∀ᵐ w ∂μ,Z t w≤a*family D Y x f w+b*family D Y y g w := by
    let m : Rep D t :=
      ⟨blend a f.val g.val,blend_valid f.property.1 g.property.1 ha hA1,by
        rw [blend_center,f.property.2,g.property.2,hAb]⟩
    have H := (hE t ht).2.1 m
    filter_upwards [H] with w hw
    simpa [family,m,blend_avg_eval,hAb] using hw
  have mid (g : Rep D y) : ∀ᵐ w ∂μ,Z t w≤a*Z x w+b*family D Y y g w := by
    let h := fun w=>(Z t w-b*family D Y y g w)/a
    have hm : Measurable h := ((hE t ht).1.sub (measurable_const.mul (avg_measurable hY g.property.1))).div_const a
    have hlow (f : Rep D x) : ∀ᵐ w ∂μ,h w≤family D Y x f w := by
      filter_upwards [low f g] with w hw
      apply (div_le_iff₀ hap).2
      linarith
    filter_upwards [(hE x hx).2.2 h hm hlow] with w hw
    have H := (div_le_iff₀ hap).1 hw
    unfold h at H
    linarith
  let h := fun w=>(Z t w-a*Z x w)/b
  have hm : Measurable h := ((hE t ht).1.sub (measurable_const.mul (hE x hx).1)).div_const b
  have hlow (g : Rep D y) : ∀ᵐ w ∂μ,h w≤family D Y y g w := by
    filter_upwards [mid g] with w hw
    apply (div_le_iff₀ hbp).2
    linarith
  filter_upwards [(hE y hy).2.2 h hm hlow] with w hw
  have H := (div_le_iff₀ hbp).1 hw
  unfold h at H
  change Z t w≤a*Z x w+b*Z y w
  linarith

theorem sufficient_full {μ : Measure Ω} [IsFiniteMeasure μ] {D : Set E} {X Y : E→Ω→ℝ}
    (hD : Convex ℝ D) (hX : Process D X) (hY : Process D Y) (h : FullTest μ D X Y) :
    ∃ Z, Process D Z ∧ ConvexProc μ D Z ∧ Sandwich μ D X Y Z := by
  obtain ⟨Z,hZm,hE⟩ := envelope_exists hX hY h
  exact ⟨Z,hZm,envelope_convex hD hY hE,envelope_sandwich hX h hE⟩

theorem separation_bound [Module.Finite ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {D : Set E} {X Y : E→Ω→ℝ} (hD : Convex ℝ D) (hX : Process D X) (hY : Process D Y) :
    (∃ Z, Process D Z ∧ ConvexProc μ D Z ∧ Sandwich μ D X Y Z) ↔
      Test μ D (Module.finrank ℝ E+1) X Y := by
  constructor
  · rintro ⟨Z,_,hc,hs⟩
    exact necessary_test hD hc hs
  · intro h
    exact sufficient_full hD hX hY (test_full h)

end StochSep

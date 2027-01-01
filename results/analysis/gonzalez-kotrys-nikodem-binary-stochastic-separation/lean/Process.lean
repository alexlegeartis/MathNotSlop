import Split
import Jensen
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open Finset Set Filter MeasureTheory Finsupp
noncomputable section
namespace StochSep
variable {E Ω : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ω]

def Process (D : Set E) (Y : E→Ω→ℝ) : Prop :=
  ∀ t∈D,Measurable (Y t)

def ConvexProc (μ : Measure Ω) (D : Set E) (Z : E→Ω→ℝ) : Prop :=
  ∀ x∈D, ∀ y∈D, ∀ a b : ℝ, 0≤a → 0≤b → a+b=1 →
    ∀ᵐ ω ∂μ,Z (a•x+b•y) ω≤a*Z x ω+b*Z y ω

def Sandwich (μ : Measure Ω) (D : Set E) (X Y Z : E→Ω→ℝ) : Prop :=
  ∀ t∈D, ∀ᵐ ω ∂μ,X t ω≤Z t ω ∧ Z t ω≤Y t ω

def Test (μ : Measure Ω) (D : Set E) (k : ℕ) (X Y : E→Ω→ℝ) : Prop :=
  ∀ f : Weight E, Valid D f → f.support.card≤k →
    ∀ᵐ ω ∂μ,X (center f) ω≤avg Y f ω

def FullTest (μ : Measure Ω) (D : Set E) (X Y : E→Ω→ℝ) : Prop :=
  ∀ f : Weight E, Valid D f →
    ∀ᵐ ω ∂μ,X (center f) ω≤avg Y f ω

theorem avg_measurable {D : Set E} {Y : E→Ω→ℝ} (hY : Process D Y) {f : Weight E}
    (hf : Valid D f) : Measurable (avg Y f) := by
  have H (i : E) (hi : i∈f.support) : Measurable (fun ω=>f i*Y i ω) :=
    measurable_const.mul (hY i (hf.points i hi))
  convert Finset.measurable_sum f.support H using 1
  funext ω
  exact avg_eval Y f ω

theorem convex01_iff (μ : Measure Ω) (D : Set E) (Z : E→Ω→ℝ) :
    ConvexProc μ D Z ↔ ∀ x∈D, ∀ y∈D, ∀ a : ℝ, 0≤a → a≤1 →
      ∀ᵐ ω ∂μ,Z (a•x+(1-a)•y) ω≤a*Z x ω+(1-a)*Z y ω := by
  constructor
  · intro h x hx y hy a ha ha1
    exact h x hx y hy a (1-a) ha (sub_nonneg.mpr ha1) (by ring)
  · intro h x hx y hy a b ha hb hab
    have H := h x hx y hy a ha (by linarith)
    rwa [show 1-a=b by linarith] at H

theorem test_full [Module.Finite ℝ E] {μ : Measure Ω} {D : Set E} {X Y : E→Ω→ℝ}
    (h : Test μ D (Module.finrank ℝ E+1) X Y) : FullTest μ D X Y := by
  have H : ∀ n : ℕ, ∀ f : Weight E, f.support.card=n → Valid D f →
        ∀ᵐ ω ∂μ,X (center f) ω≤avg Y f ω := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f hn hf
      by_cases hc : f.support.card≤Module.finrank ℝ E+1
      · exact h f hf hc
      · obtain ⟨f₀,f₁,θ,h₀,h₁,hc₀,hc₁,hn₀,hn₁,hθ,hθ1,he⟩ :=
          split_weight hf (lt_of_not_ge hc)
        have hI₀ := ih f₀.support.card (by omega) f₀ rfl h₀
        have hI₁ := ih f₁.support.card (by omega) f₁ rfl h₁
        rw [hc₀] at hI₀
        rw [hc₁] at hI₁
        filter_upwards [hI₀,hI₁] with ω hω₀ hω₁
        have hE := blend_avg_eval Y θ f₀ f₁ ω
        rw [he] at hE
        rw [hE]
        calc
          X (center f) ω = θ*X (center f) ω+(1-θ)*X (center f) ω := by ring
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hω₀ hθ)
              (mul_le_mul_of_nonneg_left hω₁ (sub_nonneg.mpr hθ1))
  exact fun f hf=>H f.support.card f rfl hf

theorem jensen {μ : Measure Ω} {D : Set E} {Z : E→Ω→ℝ} (hD : Convex ℝ D)
    (hZ : ConvexProc μ D Z) {f : Weight E} (hf : Valid D f) :
    ∀ᵐ ω ∂μ,Z (center f) ω≤avg Z f ω := by
  have H := StochJensen.finite μ D hD Z hZ f.support f id (fun i _=>hf.nonneg i)
    (mass_eq f ▸ hf.sum_one) hf.points
  simpa [center_eq,avg_eval] using H

theorem necessary_full {μ : Measure Ω} {D : Set E} {X Y Z : E→Ω→ℝ}
    (hD : Convex ℝ D) (hZ : ConvexProc μ D Z) (hXY : Sandwich μ D X Y Z) :
    FullTest μ D X Y := by
  intro f hf
  have hj := jensen hD hZ hf
  have ht := hXY (center f) (hf.center_mem hD)
  have he (i : ↥f.support) : ∀ᵐ ω ∂μ,Z i ω≤Y i ω :=
    (hXY _ (hf.points i.val i.property)).mono fun _ h=>h.2
  filter_upwards [hj,ht,ae_all_iff.mpr he] with ω hJ hT hE
  apply hT.1.trans
  apply hJ.trans
  rw [avg_eval,avg_eval]
  exact sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (hE ⟨i,hi⟩) (hf.nonneg i))

theorem necessary_test {μ : Measure Ω} {D : Set E} {X Y Z : E→Ω→ℝ} {k : ℕ}
    (hD : Convex ℝ D) (hZ : ConvexProc μ D Z) (hXY : Sandwich μ D X Y Z) :
    Test μ D k X Y := fun f hf _=>necessary_full hD hZ hXY f hf

end StochSep

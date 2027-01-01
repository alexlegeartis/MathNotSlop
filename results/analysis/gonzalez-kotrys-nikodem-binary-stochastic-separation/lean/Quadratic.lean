import Separator
import Tuple
import EssSup
open Finset Set Filter MeasureTheory Finsupp
noncomputable section
namespace StochSep
variable {E : Type*} {Ω : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ω]

def shift (q : E→ℝ) (C : Ω→ℝ) (Z : E→Ω→ℝ) (x : E) (w : Ω) : ℝ :=
  Z x w-C w*q x
def addQuad (q : E→ℝ) (C : Ω→ℝ) (Z : E→Ω→ℝ) (x : E) (w : Ω) : ℝ :=
  Z x w+C w*q x

theorem shift_addQuad (q : E→ℝ) (C : Ω→ℝ) (Z : E→Ω→ℝ) : shift q C (addQuad q C Z)=Z := by
  funext t w; unfold shift addQuad; ring
theorem addQuad_shift (q : E→ℝ) (C : Ω→ℝ) (Z : E→Ω→ℝ) : addQuad q C (shift q C Z)=Z := by
  funext t w; unfold shift addQuad; ring

theorem process_shift {D : Set E} {X : E→Ω→ℝ} (hX : Process D X) (q : E→ℝ) {C : Ω→ℝ}
    (hC : Measurable C) : Process D (shift q C X) :=
  fun t ht=>(hX t ht).sub (hC.mul measurable_const)
theorem process_addQuad {D : Set E} {X : E→Ω→ℝ} (hX : Process D X) (q : E→ℝ) {C : Ω→ℝ}
    (hC : Measurable C) : Process D (addQuad q C X) :=
  fun t ht=>(hX t ht).add (hC.mul measurable_const)

def StrongQ (μ : Measure Ω) (D : Set E) (q : E→ℝ) (C : Ω→ℝ) (Z : E→Ω→ℝ) : Prop :=
  ∀ x∈D, ∀ y∈D, ∀ a b : ℝ, 0≤a → 0≤b → a+b=1 →
    ∀ᵐ w ∂μ,Z (a•x+b•y) w≤a*Z x w+b*Z y w-C w*(a*q x+b*q y-q (a•x+b•y))

theorem strongQ_iff (μ : Measure Ω) (D : Set E) (q : E→ℝ) (C : Ω→ℝ) (Z : E→Ω→ℝ) :
    StrongQ μ D q C Z ↔ ConvexProc μ D (shift q C Z) := by
  constructor
  · intro h x hx y hy a b ha hb hab
    filter_upwards [h x hx y hy a b ha hb hab] with w hw
    unfold shift
    linarith
  · intro h x hx y hy a b ha hb hab
    filter_upwards [h x hx y hy a b ha hb hab] with w hw
    unfold shift at hw
    linarith

def StrongTuple (μ : Measure Ω) (D : Set E) (k : ℕ) (q : E→ℝ) (C : Ω→ℝ)
    (X Y : E→Ω→ℝ) : Prop :=
  ∀ n : ℕ, n≤k → ∀ t : Fin n→E, ∀ a : Fin n→ℝ,
    (∀ i,t i∈D) → (∀ i,0≤a i) → (∑ i,a i=1) →
    ∀ᵐ w ∂μ,X (∑ i,a i • t i) w≤∑ i,a i*Y (t i) w-
      C w*((∑ i,a i*q (t i))-q (∑ i,a i • t i))

theorem shift_tuple_sum {ι : Type*} [Fintype ι] (q : E→ℝ) (C : Ω→ℝ) (Y : E→Ω→ℝ)
    (a : ι→ℝ) (t : ι→E) (w : Ω) :
    (∑ i,a i*shift q C Y (t i) w)=(∑ i,a i*Y (t i) w)-C w*(∑ i,a i*q (t i)) := by
  unfold shift
  have H (i : ι) : a i*(Y (t i) w-C w*q (t i))=a i*Y (t i) w-C w*(a i*q (t i)) := by ring
  simp_rw [H,sum_sub_distrib,←Finset.mul_sum]

theorem strongTuple_iff (μ : Measure Ω) (D : Set E) (k : ℕ) (q : E→ℝ) (C : Ω→ℝ) (X Y : E→Ω→ℝ) :
    StrongTuple μ D k q C X Y ↔ TupleTest μ D k (shift q C X) (shift q C Y) := by
  constructor
  · intro h n hn t a ht ha hs
    filter_upwards [h n hn t a ht ha hs] with w hw
    rw [shift_tuple_sum]
    unfold shift
    linarith
  · intro h n hn t a ht ha hs
    filter_upwards [h n hn t a ht ha hs] with w hw
    rw [shift_tuple_sum] at hw
    unfold shift at hw
    linarith

theorem sandwich_shift (μ : Measure Ω) (D : Set E) (q : E→ℝ) (C : Ω→ℝ) (X Y Z : E→Ω→ℝ) :
    Sandwich μ D X Y Z ↔ Sandwich μ D (shift q C X) (shift q C Y) (shift q C Z) := by
  constructor <;> intro H t ht
  · filter_upwards [H t ht] with w hw
    unfold shift
    exact ⟨sub_le_sub_right hw.1 _,sub_le_sub_right hw.2 _⟩
  · filter_upwards [H t ht] with w hw
    unfold shift at hw
    exact ⟨by linarith [hw.1],by linarith [hw.2]⟩

theorem strongQ_separation [Module.Finite ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ] {D : Set E}
    {X Y : E→Ω→ℝ} (hD : Convex ℝ D) (hX : Process D X) (hY : Process D Y)
    (q : E→ℝ) {C : Ω→ℝ} (hC : Measurable C) :
    (∃ Z, Process D Z ∧ StrongQ μ D q C Z ∧ Sandwich μ D X Y Z) ↔
      StrongTuple μ D (Module.finrank ℝ E+1) q C X Y := by
  rw [strongTuple_iff,tupleTest_iff_test,←separation_bound hD
    (process_shift hX q hC) (process_shift hY q hC)]
  constructor
  · rintro ⟨Z,hZm,hZ,hS⟩
    exact ⟨shift q C Z,process_shift hZm q hC,(strongQ_iff ..).mp hZ,(sandwich_shift ..).mp hS⟩
  · rintro ⟨Z,hZm,hZ,hS⟩
    refine ⟨addQuad q C Z,process_addQuad hZm q hC,?_,?_⟩
    · rw [strongQ_iff,shift_addQuad]; exact hZ
    · rw [sandwich_shift,shift_addQuad]; exact hS

end StochSep

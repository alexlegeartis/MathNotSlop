import Counter
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset MeasureTheory
namespace Junk
noncomputable section

abbrev SignSeq := ℤ→Bool
def sign (x : Bool) : ℝ := if x then 1 else -1
def transStep (δ : ℝ) (x y : Bool) : ℝ := if x=y then δ else 1-δ
def transPow (δ : ℝ) : ℕ→Bool→Bool→ℝ
  | 0,x,y => if x=y then 1 else 0
  | n+1,x,y => ∑ z : Bool, transPow δ n x z*transStep δ z y

theorem transStep_pos {δ : ℝ} (hd : 0<δ) (h1 : δ<1) (x y : Bool) :
    0<transStep δ x y := by unfold transStep; split <;> linarith

theorem transStep_row (δ : ℝ) (x : Bool) : ∑ y : Bool, transStep δ x y=1 := by
  cases x <;> simp [Fintype.sum_bool,transStep]

theorem transStep_uniform (δ : ℝ) (y : Bool) :
    ∑ x : Bool, (1/2:ℝ)*transStep δ x y=1/2 := by
  cases y <;> simp [Fintype.sum_bool,transStep] <;> ring

/-- Exact elementary transition-matrix powers. -/
theorem transPow_formula (δ : ℝ) (n : ℕ) (x y : Bool) :
    transPow δ n x y=(1+sign x*sign y*(2*δ-1)^n)/2 := by
  induction n generalizing x y with
  | zero => cases x <;> cases y <;> norm_num [transPow,sign]
  | succ n ih =>
    rw [transPow,Fintype.sum_bool,ih,ih,pow_succ]
    cases x <;> cases y <;> simp [sign,transStep] <;> ring

def signShift (k : ℤ) (w : SignSeq) : SignSeq := fun i=>w (i+k)

theorem signShift_measurable (k : ℤ) : Measurable (signShift k) := by
  apply measurable_pi_lambda; intro i; exact measurable_pi_apply (i+k)

/-- The standard stationary two-sided binary Markov law, given by its
    consecutive-cylinder distributions and its two-time distributions.
    The latter follow from summing intermediate states (matrix powers).
    These are entirely pre-polymer known facts. -/
structure MarkovSpec (δ : ℝ) (μ : Measure SignSeq) : Prop where
  probability : IsProbabilityMeasure μ
  stationary : ∀ k : ℤ, μ.map (signShift k)=μ
  blocks : ∀ (i : ℤ) (m : ℕ) (a : Fin (m+1)→Bool),
    μ.real {w | ∀ j : Fin (m+1), w (i+(j.val:ℤ))=a j} =
      (1/2:ℝ)*∏ j : Fin m, transStep δ (a j.castSucc) (a j.succ)
  pairs : ∀ (i j : ℤ), i≤j → ∀ x y : Bool,
    μ.real {w | w i=x ∧ w j=y} =
      (1/2:ℝ)*transPow δ (Int.toNat (j-i)) x y

/-- Standard stationary Markov chain existence theorem, e.g.
    Jakšić–Pillet–Rey-Bellet arXiv:1009.3248v2, §10.5 p61.
    Uniform invariant law and strictly positive transition matrix checked above.
    The pair formula is the ordinary finite-dimensional marginal, with
    matrix powers, not the new polymer assertion. -/
def MarkovExistPrior : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∃ μ : Measure SignSeq, MarkovSpec δ μ

/-- Exponential strong mixing for the process, expressed directly for
    measurable past and future coordinate events. -/
def GeomMix {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (μ : Measure Ω) (X : Ω→ℤ→A) : Prop :=
  ∃ C α : ℝ, 0<C ∧ 0<α ∧ α<1 ∧
    ∀ k : ℕ, 1≤k →
    ∀ (U : Set ({i : ℤ // i ≤ 0 }→A)) (V : Set ({i : ℤ // (k:ℤ) ≤ i }→A)),
      MeasurableSet U → MeasurableSet V →
      |μ.real (((fun w i => X w i.val) ⁻¹' U) ∩ ((fun w i => X w i.val) ⁻¹' V)) -
        μ.real ((fun w i => X w i.val) ⁻¹' U)*μ.real ((fun w i => X w i.val) ⁻¹' V)|≤C*α^k

/-- Bradley (2005), Probability Surveys 2, p118, Theorem 3.1:
    a strictly stationary irreducible aperiodic finite-state Markov chain
    is strongly mixing at least exponentially fast. For 0<δ<1, both transitions
    and both self-loops are positive. -/
def MarkovMixPrior : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∀ μ : Measure SignSeq, MarkovSpec δ μ → GeomMix μ (fun w => w)

theorem mix_transform {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure Ω} {X : Ω→ℤ→A} (h : GeomMix μ X) (F : A→B) (hF : Measurable F) :
    GeomMix μ (fun w i => F (X w i)) := by
  obtain ⟨C,α,hC,hα,hα1,h⟩ := h
  refine ⟨C,α,hC,hα,hα1,?_⟩
  intro k hk U V hU hV
  let G : ({i : ℤ // i ≤ 0 }→A)→({i : ℤ // i ≤ 0 }→B) := fun x i => F (x i)
  let H : ({i : ℤ // (k:ℤ) ≤ i }→A)→({i : ℤ // (k:ℤ) ≤ i }→B) := fun x i => F (x i)
  have hg : Measurable G := measurable_pi_lambda _ (fun i => hF.comp (measurable_pi_apply i))
  have hh : Measurable H := measurable_pi_lambda _ (fun i => hF.comp (measurable_pi_apply i))
  exact h k hk (G ⁻¹' U) (H ⁻¹' V) (hg hU) (hh hV)

theorem integral_finite_push {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [Fintype A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω→A) (hg : Measurable g) (f : A→ℝ) :
    (∫ w, f (g w) ∂μ)=∑ x : A, μ.real (g ⁻¹' {x})*f x := by
  have hf : Measurable f := Measurable.of_discrete
  letI : IsProbabilityMeasure (μ.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  have H (x : A) : ‖f x‖≤∑ y, ‖f y‖ :=
    single_le_sum (f:=fun y => ‖f y‖) (fun _ _ => norm_nonneg _) (mem_univ x)
  have hi : Integrable f (μ.map g) := Integrable.of_bound hf.aestronglyMeasurable _ (ae_of_all _ H)
  rw [← integral_map hg.aemeasurable hf.aestronglyMeasurable,integral_fintype hi]
  apply sum_congr rfl
  intro x _
  simp [measureReal_def,Measure.map_apply hg (MeasurableSet.singleton x),smul_eq_mul]

theorem markov_corr_ordered {δ : ℝ} {μ : Measure SignSeq} (h : MarkovSpec δ μ)
    (i j : ℤ) (hij : i≤j) :
    (∫ w, sign (w i)*sign (w j) ∂μ)=(2*δ-1)^(Int.toNat (j-i)) := by
  letI : IsProbabilityMeasure μ := h.probability
  let g : SignSeq→Bool×Bool := fun w => (w i,w j)
  have hg : Measurable g := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have H := integral_finite_push μ g hg (fun xy => sign xy.1*sign xy.2)
  change (∫ w,sign (w i)*sign (w j) ∂μ)=∑ xy : Bool×Bool, μ.real (g⁻¹' {xy})*(sign xy.1*sign xy.2) at H
  rw [H]
  have hμ (xy : Bool×Bool) : μ.real (g ⁻¹' {xy})=(1/2:ℝ)*transPow δ (Int.toNat (j-i)) xy.1 xy.2 := by
    have he : g ⁻¹' {xy}={w | w i=xy.1 ∧ w j=xy.2} := by
      ext w; simp [g,Prod.ext_iff]
    rw [he,h.pairs i j hij]
  simp [hμ,transPow_formula,Fintype.sum_prod_type,Fintype.sum_bool,sign]
  ring

theorem markov_corr {δ : ℝ} {μ : Measure SignSeq} (h : MarkovSpec δ μ) (i j : ℤ) :
    (∫ w, sign (w i)*sign (w j) ∂μ)=(2*δ-1)^(Int.natAbs (j-i)) := by
  by_cases hij : i≤j
  · rw [markov_corr_ordered h i j hij]
    congr 1
    omega
  · have H : (∫ w, sign (w i)*sign (w j) ∂μ)=(∫ w, sign (w j)*sign (w i) ∂μ) := by
      congr 1; funext w; ring
    rw [H,markov_corr_ordered h j i (by omega)]
    congr 1
    omega

end
end Junk


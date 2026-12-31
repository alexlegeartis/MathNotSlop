import MeasurableMasks
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
namespace Burton
open MeasureTheory Set
open scoped ENNReal

abbrev Cube (I:Type) := I→Bit

def cut {I:Type} (F:Finset I) (x:Cube I) : F→Bit := fun i=>x i.val
def cutSet {I:Type} (S:Set I) (x:Cube I) : S→Bit := fun i=>x i.val

theorem measurable_cut {I:Type} (F:Finset I) : Measurable (cut F) :=
  measurable_pi_lambda _ fun i=>measurable_pi_apply i.val
theorem measurable_cutSet {I:Type} (S:Set I) : Measurable (cutSet S) :=
  measurable_pi_lambda _ fun i=>measurable_pi_apply i.val

def cylinder {I:Type} (F:Finset I) (a:F→Bit) : Set (Cube I) := (cut F) ⁻¹' {a}
theorem cylinder_measurable {I:Type} (F:Finset I) (a:F→Bit) : MeasurableSet (cylinder F a) :=
  measurable_cut F (measurableSet_singleton a)

/-- Exact fair law on countable products, specified by all finite
cylinder probabilities. -/
def Fair {I:Type} (μ:Measure (Cube I)) : Prop :=
  μ univ=1 ∧ ∀F:Finset I,∀a:F→Bit, μ (cylinder F a)=(1/2:ℝ≥0∞)^F.card

def IndependentMaps {Ω A B:Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (μ:Measure Ω) (f:Ω→A) (g:Ω→B) : Prop :=
  ∀s:Set A,∀t:Set B,MeasurableSet s→MeasurableSet t→
    μ (f ⁻¹' s ∩ g ⁻¹' t)=μ (f ⁻¹' s)*μ (g ⁻¹' t)

theorem independent_comp {Ω A B A' B':Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace A'] [MeasurableSpace B'] {μ:Measure Ω} {f:Ω→A} {g:Ω→B}
    (h:IndependentMaps μ f g) {F:A→A'} {G:B→B'} (hF:Measurable F) (hG:Measurable G) :
    IndependentMaps μ (F∘f) (G∘g) := by
  intro s t hs ht
  exact h _ _ (hF hs) (hG ht)

/-- Precisely stated classical product-measure inputs. The first five
are consequences of Kolmogorov's extension/uniqueness theorem and the
pi-lambda theorem for independent coordinate families. The infinite
word assertion is the independent-events Borel–Cantelli lemma applied
to a fixed positive-probability cylinder on disjoint finite blocks. -/
structure FairProductFacts : Prop where
  existsLaw : ∀ (I:Type) [Countable I],∃μ:Measure (Cube I),Fair μ
  uniqueLaw : ∀ {I:Type} [Countable I],∀μ ν:Measure (Cube I),Fair μ→Fair ν→μ=ν
  renameLaw : ∀ {I J:Type} [Countable I] [Countable J],∀e:I≃J,∀μ:Measure (Cube I),
    Fair μ→Fair (Measure.map (fun x:Cube I=>x∘e.symm) μ)
  joinLaw : ∀ {I J:Type} [Countable I] [Countable J],∀μ:Measure (Cube I),∀ν:Measure (Cube J),
    Fair μ→Fair ν→Fair (Measure.map (fun p:Cube I×Cube J=>Sum.elim p.1 p.2) (μ.prod ν))
  disjointLaw : ∀ {I:Type} [Countable I],∀μ:Measure (Cube I),Fair μ→∀S T:Set I,
    Disjoint S T→IndependentMaps μ (cutSet S) (cutSet T)
  patternOccurs : ∀ {I J:Type} [Countable I] [Fintype J],∀μ:Measure (Cube I),Fair μ→
    ∀bank:ℕ×J→I,Function.Injective bank→∀word:J→Bit,
    ∀ᵐx∂μ, ∃n:ℕ,∀j:J,x (bank (n,j))=word j

/-- Fubini's theorem: fiberwise measure-preserving, jointly measurable
transformations preserve the product law when the base is fixed. -/
def SkewProductFact : Prop :=
  ∀ (A B:Type) [MeasurableSpace A] [MeasurableSpace B],
    ∀ (μ:Measure A) (ν:Measure B), μ univ=1→ν univ=1→∀T:A×B→B,
    Measurable T→(∀a,Measure.map (fun b=>T (a,b)) ν=ν)→
    Measure.map (fun p:A×B=>(p.1,T p)) (μ.prod ν)=μ.prod ν

theorem measurable_retarget_fixed {P B:Type} [DecidableEq P] (S:System P B) (v w:Pivot S) :
    Measurable (retarget S v w) := by
  apply measurable_pi_lambda
  intro p
  let K:=close S {p}
  have hp:p∈K:=subset_close S _ (Finset.mem_singleton_self p)
  apply CylinderHelp.local_meas K
  intro x y h
  exact retarget_local S v w x y K (close_closed S _) h hp

theorem retarget_cut_eq {P B:Type} [DecidableEq P] (S:System P B) (v w:Pivot S)
    (K:Finset P) (hK:Closed S K) :
    cut K ∘ retarget S v w = (retargetEquiv S v w K hK) ∘ cut K := by
  funext u p
  exact (retargetFinite_val S v w K hK u p).symm

/-- The retargeting inverse on a finite closed set is a genuine
permutation; it preserves the finite uniform marginal. -/
theorem retarget_finite_law {P B:Type} [DecidableEq P] (S:System P B) (v w:Pivot S)
    (K:Finset P) (hK:Closed S K) (μ:Measure (Cube P)) (hμ:Fair μ) :
    Measure.map (retargetEquiv S v w K hK) (Measure.map (cut K) μ)=Measure.map (cut K) μ := by
  have hm:Measurable (retargetEquiv S v w K hK):=measurable_of_finite _
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  have he:(retargetEquiv S v w K hK) ⁻¹' {a}={(retargetEquiv S v w K hK).symm a}:=by ext x; simp [←Equiv.eq_symm_apply]
  rw [he,Measure.map_apply (measurable_cut K) (measurableSet_singleton _),
    Measure.map_apply (measurable_cut K) (measurableSet_singleton _)]
  exact (hμ.2 K _).trans (hμ.2 K _).symm

/-- Every fair cylinder marginal is unchanged by the entire triangular
retargeting, because it lies in a finite closed dependency set. -/
theorem retarget_preserving {P B:Type} [Countable P] [DecidableEq P]
    (facts:FairProductFacts) (S:System P B) (v w:Pivot S)
    (μ:Measure (Cube P)) (hμ:Fair μ) :
    Measure.map (retarget S v w) μ=μ := by
  have hm:=measurable_retarget_fixed S v w
  apply facts.uniqueLaw _ _ _ _
  · refine ⟨?_,?_⟩
    · rw [Measure.map_apply hm MeasurableSet.univ]
      simpa using hμ.1
    · intro F a
      let K:=close S F
      let hK:=close_closed S F
      have hF:F⊆K:=subset_close S F
      let r:(K→Bit)→(F→Bit):=fun z p=>z ⟨p.val,hF p.property⟩
      have hr:Measurable r:=measurable_of_finite _
      have hcut:cut F=r∘cut K:=rfl
      have hret:Measure.map (cut K) (Measure.map (retarget S v w) μ)=Measure.map (cut K) μ:=by
        rw [Measure.map_map (measurable_cut K) hm,retarget_cut_eq S v w K hK,
          ←Measure.map_map (measurable_of_finite _) (measurable_cut K)]
        exact retarget_finite_law S v w K hK μ hμ
      have hmap:Measure.map (cut F) (Measure.map (retarget S v w) μ)=Measure.map (cut F) μ:=by
        rw [hcut,←Measure.map_map hr (measurable_cut K),←Measure.map_map hr (measurable_cut K),hret]
      have he:=congrArg (fun ν:Measure (F→Bit)=>ν {a}) hmap
      rw [Measure.map_apply (measurable_cut F) (measurableSet_singleton _),
        Measure.map_apply (measurable_cut F) (measurableSet_singleton _)] at he
      exact he.trans (hμ.2 F a)
  · exact hμ

end Burton

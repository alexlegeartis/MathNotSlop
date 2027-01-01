import KernelMain
import PathLaw
namespace CompactChain
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- Standard stationary Markov extension and its usual conditional probability
formulas on Polish Borel spaces (Tong–van Handel, §4.1.2, p.35 of
the 26 June 2013 author version). Compact metric spaces are
Polish. No mixing or separation is presumed. -/
def StandardExtension : Prop :=
  ∀ (S : Type) [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S],
    ExtensionInput S

local instance : MeasurableSpace Palette := borel Palette
local instance : BorelSpace Palette := ⟨rfl⟩
variable (e:Data↪ℕ)
local instance : MeasurableSpace (Space e) := borel (Space e)
local instance : BorelSpace (Space e) := ⟨rfl⟩
local instance : Countable (Space e) := space_countable e

def colorPath (x : ℤ → Space e) : ℤ → Palette := fun i=> (x i).1
lemma measurable_colorPath : Measurable (colorPath e) := by
  apply measurable_pi_lambda
  intro i
  exact (continuous_fst.measurable).comp (measurable_pi_apply i)

lemma p_eq_color (s t:Space e) (h:s.1=t.1) : pActual e s t=0 := by
  have he : ((realizeEquiv e).symm s).1=((realizeEquiv e).symm t).1 := by
    exact congrArg paletteEquiv.symm h
  unfold pActual
  generalize hs:(realizeEquiv e).symm s=x at he ⊢
  generalize ht:(realizeEquiv e).symm t=y at he ⊢
  rcases x with ⟨i,a⟩; rcases y with ⟨j,b⟩
  change i=j at he; subst j
  exact p_same_color _ _ _
lemma color_good (s:Space e) : P e s {t | s.1≠t.1}=1 := by
  letI : IsProbabilityMeasure (P e s) := (actual_kernel e).2.2.1 s
  let bad : Set (Space e) := {t|s.1=t.1}
  have hb : MeasurableSet bad := (isClosed_eq continuous_const continuous_fst).measurableSet
  have hz : P e s bad=0 := by
    rw [P,transK,atoms,Measure.sum_apply _ hb]
    apply ENNReal.tsum_eq_zero.2
    intro t;rw [Measure.smul_apply,Measure.dirac_apply' t hb]
    by_cases h:t∈bad
    · have hp := p_eq_color e s t h
      simp [hp]
    · simp [Set.indicator_of_notMem h]
  have hc : {t : Space e|s.1≠t.1}=badᶜ := by rfl
  rw [hc,measure_compl hb (by rw [hz];simp),hz,measure_univ,tsub_zero]

lemma path_extension (ext:StandardExtension) : ∃ ν : Measure (ℤ→Space e), PathLaw (μ e) (P e) ν := by
  letI : CompactSpace (Space e) := space_compact e
  have H := actual_kernel e
  exact ext (Space e) (μ e) (P e) H.1 H.2.1 H.2.2.1 H.2.2.2.1

def IndepHalves {S:Type} [MeasurableSpace S] (ν:Measure (ℤ→S)) : Prop :=
  ∀ i:ℤ, ∀ A B, PastEv i A → FutureEv (i+2) B → ν (A∩B)=ν A*ν B
def Stationary {S:Type} [MeasurableSpace S] (ν:Measure (ℤ→S)) : Prop :=
  ∀ i:ℤ, ∀ A:Set (ℤ→S), MeasurableSet A → ν {x | (fun j=>x (j+i))∈A}=ν A
def Indep02 {S:Type} [MeasurableSpace S] (ν:Measure (ℤ→S)) : Prop :=
  ∀ A B:Set S, MeasurableSet A → MeasurableSet B →
    ν ({x | x 0∈A}∩{x | x 2∈B})=ν {x | x 0∈A}*ν {x | x 2∈B}

theorem color_push (ν:Measure (ℤ→Space e)) (hstat:Stationary ν) (hind:IndepHalves ν) :
    Stationary (ν.map (colorPath e)) ∧ IndepHalves (ν.map (colorPath e)) := by
  have hm := measurable_colorPath e
  constructor
  · intro i A ha
    have H : MeasurableSet {x : ℤ→Palette | (fun j=>x (j+i))∈A} :=
      (measurable_pi_lambda _ (fun j=>measurable_pi_apply (j+i))) ha
    rw [Measure.map_apply hm H,Measure.map_apply hm ha]
    exact hstat i ((colorPath e) ⁻¹' A) (hm ha)
  · intro i A B ha hb
    rw [Measure.map_apply hm (ha.1.inter hb.1),Measure.map_apply hm ha.1,Measure.map_apply hm hb.1]
    change ν ((colorPath e ⁻¹' A)∩(colorPath e ⁻¹' B))=_
    exact hind i _ _ ⟨hm ha.1,fun x y eq=>ha.2 _ _ (fun j hj=>congrArg Prod.fst (eq j hj))⟩
      ⟨hm hb.1,fun x y eq=>hb.2 _ _ (fun j hj=>congrArg Prod.fst (eq j hj))⟩

theorem path_conclusions (ext:StandardExtension) :
    ∃ ν:Measure (ℤ→Space e), PathLaw (μ e) (P e) ν ∧
      Indep02 ν ∧ IndepHalves ν ∧ (∀ᵐ x ∂ν, ∀ i:ℤ,1≤dist (x i) (x (i+1))) ∧
      Finite Palette ∧ IsProbabilityMeasure (ν.map (colorPath e)) ∧
      Stationary (ν.map (colorPath e)) ∧ IndepHalves (ν.map (colorPath e)) ∧
      (∀ᵐ x ∂(ν.map (colorPath e)), ∀ i:ℤ,x i≠x (i+1)) := by
  obtain ⟨ν,h⟩ := path_extension e ext
  have H := actual_kernel e
  have hm := measurable_colorPath e
  have hstat : Stationary ν := h.stationary
  have hind : IndepHalves ν := independent_halves h H.2.2.2.2
  have hd : MeasurableSet {z:Space e×Space e|1≤dist z.1 z.2} :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).measurableSet
  have hj : ∀ᵐ x ∂ν, ∀ i:ℤ,1≤dist (x i) (x (i+1)) :=
    all_edges h _ hd (jump_bound e) H.1
  have hc : MeasurableSet {z:Space e×Space e|z.1.1≠z.2.1} :=
    (isClosed_eq (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)).isOpen_compl.measurableSet
  have hp : ∀ᵐ x ∂ν, ∀ i:ℤ,(colorPath e x) i≠(colorPath e x) (i+1) :=
    all_edges h _ hc (color_good e) H.1
  letI := h.prob
  have hprob : IsProbabilityMeasure (ν.map (colorPath e)) := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hproper : ∀ᵐ x ∂(ν.map (colorPath e)), ∀ i:ℤ,x i≠x (i+1) := by
    have hmeas : MeasurableSet {x : ℤ→Palette | ∀ i:ℤ,x i≠x (i+1)} := by
      have H (i:ℤ) : MeasurableSet {x:ℤ→Palette|x i≠x (i+1)} :=
        (measurableSet_eq_fun
          (show Measurable (fun x:ℤ→Palette=>x i) from measurable_pi_apply i)
          (show Measurable (fun x:ℤ→Palette=>x (i+1)) from measurable_pi_apply (i+1))).compl
      rw [show {x:ℤ→Palette|∀ i:ℤ,x i≠x (i+1)}=⋂ i:ℤ,{x:ℤ→Palette|x i≠x (i+1)} by ext x;simp]
      exact MeasurableSet.iInter H
    exact (ae_map_iff hm.aemeasurable hmeas).2 hp
  have hf : Finite Palette := Finite.of_equiv Color paletteEquiv
  have he := color_push e ν hstat hind
  exact ⟨ν,h,independent_pair h H.2.2.2.2,hind,hj,hf,hprob,he.1,he.2,hproper⟩
end
end CompactChain

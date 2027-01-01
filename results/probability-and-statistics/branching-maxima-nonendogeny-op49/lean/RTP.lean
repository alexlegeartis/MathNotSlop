import Hist
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace Branch

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- A real-valued invariant recursive tree process on the full tree of
potential descendants. Innovations may contain arbitrary additional data;
only measurable presence and real displacement projections enter the
maximum recursion. Independence is at each generation cut (not
conditional independence given the parent's value). -/
structure RTP where
  dummy : Θ
  innov : Ω → Hist Θ
  present : Θ → ℕ → Bool
  weight : Θ → ℕ → ℝ
  Z : Ω → Node → ℝ
  innov_meas : Measurable innov
  present_meas : ∀ i, Measurable (fun θ => present θ i)
  weight_meas : ∀ i, Measurable (fun θ => weight θ i)
  Z_meas : ∀ v, Measurable (fun ω => Z ω v)
  recursion : ∀ᵐ ω ∂μ, Recursion present weight (innov ω) (Z ω)
  marginal : ∀ v, μ.map (fun ω => Z ω v) = μ.map (fun ω => Z ω [])
  boundary_indep : ∀ n > 0, iIndepFun (fun v : Depth n => fun ω => Z ω v.val) μ
  past_indep : ∀ n > 0,
    IndepFun (history dummy innov n) (fun ω (v : Depth n) => Z ω v.val) μ

namespace RTP
variable {μ} (P : RTP (Θ:=Θ) μ)

noncomputable def law : Measure ℝ := μ.map (fun ω => P.Z ω [])
instance law_probability : IsProbabilityMeasure P.law :=
  Measure.isProbabilityMeasure_map (P.Z_meas []).aemeasurable

def upper (n : ℕ) : Ω → Hist Θ := history P.dummy P.innov n
def frontier (n : ℕ) : Ω → Depth n → ℝ := fun ω v => P.Z ω v.val

def filtration (P : RTP (Θ:=Θ) μ) :=
  histFiltration P.dummy P.innov P.innov_meas

lemma upper_meas (n : ℕ) : Measurable (P.upper n) :=
  (meas_trunc P.dummy n).comp P.innov_meas

lemma frontier_meas (n : ℕ) : Measurable (P.frontier n) :=
  measurable_pi_lambda _ fun v => P.Z_meas v.val

lemma frontier_law (n : ℕ) (hn : 0 < n) :
    μ.map (P.frontier n) = Measure.infinitePi (fun _ : Depth n => P.law) := by
  have H := (P.boundary_indep n hn).map_fun_eq_infinitePi_map (fun (v : Depth n) => P.Z_meas v.val)
  change μ.map (fun ω (v : Depth n) => P.Z ω v.val) = _
  rw [H]
  congr 1
  funext v
  exact P.marginal v.val

lemma product_law (n : ℕ) (hn : 0 < n) :
    μ.map (fun ω => (P.upper n ω,P.frontier n ω)) =
      (μ.map (P.upper n)).prod (Measure.infinitePi (fun _ : Depth n => P.law)) := by
  rw [← P.frontier_law n hn]
  exact (P.past_indep n hn).map_prod_eq_prod_map_map (P.upper_meas n).aemeasurable (P.frontier_meas n).aemeasurable

def exceedRoot (P : RTP (Θ:=Θ) μ) (t : ℝ) : Set Ω := {ω | t < P.Z ω []}

lemma root_meas (t : ℝ) : MeasurableSet (P.exceedRoot t) :=
  measurableSet_lt measurable_const (P.Z_meas [])

lemma law_tail (t : ℝ) : P.law (Ioi t) = μ (P.exceedRoot t) :=
  Measure.map_apply (P.Z_meas []) measurableSet_Ioi

lemma cut_event (n : ℕ) (t : ℝ) :
    P.exceedRoot t =ᵐ[μ]
      (fun ω => (P.upper n ω,P.frontier n ω)) ⁻¹' exceedSet P.present P.weight n t := by
  filter_upwards [P.recursion] with ω hω
  apply propext
  change t < P.Z ω [] ↔ (P.upper n ω,P.frontier n ω) ∈ _
  rw [expand hω n [] t]
  simp only [exceedSet,mem_setOf_eq,frontier,List.nil_append]
  have hh (v : Node) (hv : v.length < n) : P.upper n ω v = P.innov ω v := by
    simp [upper,history,trunc,hv]
  constructor
  · rintro ⟨v,hv,hl,ht⟩
    have hc := path_congr (present:=P.present) (weight:=P.weight) hh [] v (by simpa [hv])
    exact ⟨⟨v,hv⟩,hc.1.mpr hl,by rwa [hc.2]⟩
  · rintro ⟨v,hl,ht⟩
    have hc := path_congr (present:=P.present) (weight:=P.weight) hh [] v.val (by simpa using v.property.le)
    exact ⟨v.val,v.property,hc.1.mp hl,by rwa [← hc.2]⟩

/-- The probability of a root exceedance is the integral of the exact
boundary-event probabilities over the upper innovations. -/
lemma root_integral (n : ℕ) (hn : 0 < n) (t : ℝ) :
    μ (P.exceedRoot t) =
      ∫⁻ H, Measure.infinitePi (fun _ : Depth n => P.law)
        {z : Depth n → ℝ | (H,z) ∈ exceedSet P.present P.weight n t} ∂μ.map (P.upper n) := by
  rw [measure_congr (P.cut_event n t)]
  have he := exceedSet_meas P.present_meas P.weight_meas n t
  rw [← Measure.map_apply ((P.upper_meas n).prodMk (P.frontier_meas n)) he,
    P.product_law n hn,Measure.prod_apply he]
  rfl

/-- The positive-displacement event uses *any* child, without assuming
the displacements are sorted. -/
def positiveHistory (P : RTP (Θ:=Θ) μ) (δ : ℝ) : Set (Hist Θ) :=
  {H | ∃ i, P.present (H []) i = true ∧ δ ≤ P.weight (H []) i}

def positiveEvent (P : RTP (Θ:=Θ) μ) (δ : ℝ) : Set Ω :=
  P.innov ⁻¹' P.positiveHistory δ

lemma positiveHistory_meas (δ : ℝ) : MeasurableSet (P.positiveHistory δ) := by
  have E : P.positiveHistory δ =
      ⋃ i : ℕ, {H : Hist Θ | P.present (H []) i = true ∧ δ ≤ P.weight (H []) i} := by
    ext H; simp [positiveHistory]
  rw [E]
  apply MeasurableSet.iUnion
  intro i
  exact (((P.present_meas i).comp (measurable_pi_apply [])) (measurableSet_singleton true)).inter
    (measurableSet_le measurable_const ((P.weight_meas i).comp (measurable_pi_apply [])))

lemma positive_meas (δ : ℝ) : MeasurableSet (P.positiveEvent δ) :=
  P.innov_meas (P.positiveHistory_meas δ)

lemma positive_cut (δ : ℝ) :
    (μ.map (P.upper 1)) (P.positiveHistory δ) = μ (P.positiveEvent δ) := by
  rw [Measure.map_apply (P.upper_meas 1) (P.positiveHistory_meas δ)]
  congr 1
end RTP
end Branch

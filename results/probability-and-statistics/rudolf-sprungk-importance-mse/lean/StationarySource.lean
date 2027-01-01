import SourceResult
import Mathlib.MeasureTheory.Measure.Prod
open Set Finset Filter MeasureTheory Topology ENNReal
noncomputable section
namespace RS
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable {μ : Measure Ω} {π : Measure S}
variable {F : Hist Ω} {X Y : ℕ→Ω→S} {P : S→Measure S} {weight : S×S→ℝ}

/-- The fixed proposal kernel is measurable on measurable sets and has probability rows.
Only the state marginal is assumed stationary. -/
structure StationaryMH (μ : Measure Ω) (π : Measure S) (F : Hist Ω) (X Y : ℕ→Ω→S)
    (P : S→Measure S) (weight : S×S→ℝ) : Prop where
  adaptX : ∀ i, Measurable[F.σ i] (X i)
  adaptY : ∀ i, Measurable[F.σ (i+1)] (Y i)
  rowProb : ∀ x, IsProbabilityMeasure (P x)
  rowMeas : ∀ t : Set S, MeasurableSet t → Measurable (fun x=>P x t)
  weight_meas : Measurable weight
  weight_nonneg : ∀ z,0≤weight z
  density : ∀ x,(P x).withDensity (fun y=>ENNReal.ofReal (weight (x,y)))=π
  proposal_law : CondKernel μ F X Y P
  lawX : ∀ i,Measure.map (X i) μ=π

theorem StationaryMH.measX (M : StationaryMH μ π F X Y P weight) (i : ℕ) : Measurable (X i) :=
  (M.adaptX i).mono (F.le i) le_rfl
theorem StationaryMH.measY (M : StationaryMH μ π F X Y P weight) (i : ℕ) : Measurable (Y i) :=
  (M.adaptY i).mono (F.le _) le_rfl

/-- State marginal stationarity and the common proposal law force joint stationarity.
This checks the bridge using rectangle indicators and finite-measure uniqueness. -/
theorem StationaryMH.law_pair [IsProbabilityMeasure μ] (M : StationaryMH μ π F X Y P weight)
    (i : ℕ) : Measure.map (fun w=>(X i w,Y i w)) μ=Measure.map (fun w=>(X 0 w,Y 0 w)) μ := by
  classical
  refine Measure.ext_prod fun {s} {t} hs ht=>?_
  let k : (S×S)→ℝ := Set.indicator (s ×ˢ t) (fun _=>1)
  have hk : Measurable k := measurable_const.indicator (hs.prod ht)
  have hb (z : S×S) : |k z|≤1 := by
    by_cases hz : z∈s ×ˢ t <;> simp [k,hz]
  have hR : ∃ L:ℝ,∀ x,Integrable (fun y=>k (x,y)) (P x) ∧
      (∫ y,|k (x,y)| ∂P x)≤L := by
    refine ⟨1,fun x=>?_⟩
    letI := M.rowProb x
    have hm : Measurable (fun y=>k (x,y)) := hk.comp (measurable_const.prodMk measurable_id)
    have hi : Integrable (fun y=>k (x,y)) (P x) :=
      integrable_bounded hm (Eventually.of_forall fun y=>hb (x,y))
    refine ⟨hi,?_⟩
    calc
      _ ≤ ex (P x) (fun _=>1) := ex_mono hi.abs (integrable_const _) (Eventually.of_forall fun y=>hb (x,y))
      _ = 1 := ex_const _
  let r : S→ℝ := s.indicator (fun x=>(P x).real t)
  have hr : Measurable r := (ENNReal.measurable_toReal.comp (M.rowMeas t ht)).indicator hs
  have er (x : S) : (∫ y,k (x,y) ∂P x)=r x := by
    by_cases hx : x∈s
    · have he : (fun y=>k (x,y))=t.indicator (1 : S→ℝ) := by
        funext y
        by_cases hy : y∈t <;> simp [k,hx,hy]
      rw [he,integral_indicator_one ht,show r x=(P x).real t by simp [r,hx]]
    · have he : (fun y=>k (x,y))=0 := by
        funext y; simp [k,hx]
      rw [he]; simp [r,hx]
  have H (j : ℕ) : (Measure.map (fun w=>(X j w,Y j w)) μ).real (s ×ˢ t)=ex π r := by
    have hj := (M.measX j).prodMk (M.measY j)
    calc
      _ = ex (Measure.map (fun w=>(X j w,Y j w)) μ) k := (integral_indicator_one (hs.prod ht)).symm
      _ = ex μ (fun w=>k (X j w,Y j w)) := integral_map hj.aemeasurable hk.aestronglyMeasurable
      _ = ex μ (fun w=>r (X j w)) := by
        have E := (M.proposal_law j k hk hR).2 (fun _=>1) measurable_const ⟨1,fun _=>by norm_num⟩
        simp only [one_mul,er] at E
        exact E
      _ = ex π r := by
        rw [← M.lawX j]
        exact (integral_map (M.measX j).aemeasurable hr.aestronglyMeasurable).symm
  exact (measureReal_eq_measureReal_iff).1 ((H i).trans (H 0).symm)

theorem StationaryMH.toMHData [IsProbabilityMeasure μ] (M : StationaryMH μ π F X Y P weight) :
    MHData μ π F X Y P weight :=
  ⟨M.adaptX,M.adaptY,M.weight_meas,M.weight_nonneg,M.density,M.proposal_law,M.lawX 0,M.law_pair⟩

/-- Complete source theorem: all assumptions are the original stationary fixed-proposal
model, normalized density and a bounded measurable observable with finite CLT variance. -/
theorem stationary_source_full [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (M : StationaryMH μ π F X Y P weight) {f : S→ℝ} (hf : Measurable f)
    (hfb : ∃ L : ℝ,∀ y,|f y|≤L) {B : ℝ} (hB : 0≤B)
    (hb : ∀ y,|centerObs π f y|≤B)
    (hvar : Integrable (fun w=>(weight (X 0 w,Y 0 w)*centerObs π f (Y 0 w)) ^ 2) μ) :
    let a := ex π (fun y=>|centerObs π f y|)
    let v := ex μ (fun w=>(weight (X 0 w,Y 0 w)*centerObs π f (Y 0 w)) ^ 2)
    let err := fun n w=>rawEstimator n weight X Y f w-ex π f
    (0<a → ∀ n : ℕ,0<n → (n:ℝ)*sqMom μ (err n)≤B^2/a^2*(Real.sqrt v+Real.sqrt (v-a^2))^2 ∧
        (n:ℝ)*sqMom μ (err n)≤4*(B/a)^2*v) ∧
    (a=0 → ∀ n : ℕ,∀ᵐ w ∂μ,err n w=0) ∧
    Tendsto (fun n : ℕ=>(n:ℝ)*sqMom μ (err n)) atTop (𝓝 v) := by
  obtain ⟨L,hL⟩ := hfb
  exact source_full M.toMHData hf (integrable_bounded hf (Eventually.of_forall hL)) hB hb hvar
end RS

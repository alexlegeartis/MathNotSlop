import MeasurableOps
import Normalize
import Mathlib.MeasureTheory.Measure.GiryMonad
open MeasureTheory Set
open scoped ENNReal
namespace RV
noncomputable section
variable {A C X Y : Type*} [MeasurableSpace A] [MeasurableSpace C]
  [MeasurableSpace X] [MeasurableSpace Y]
def bary (P : Measure A) (f : A → Measure X) := Measure.join (P.map f)
lemma bary_apply (P : Measure A) {f : A → Measure X} (hf : Measurable f)
    {s : Set X} (hs : MeasurableSet s) :
    bary P f s = ∫⁻ a, f a s ∂P := by
  rw [bary, Measure.join_apply hs, lintegral_map (Measure.measurable_coe hs) hf]
lemma bary_prod (P : Measure A) (Q : Measure C) [SFinite P] [SFinite Q]
    {f : A → Measure X} {g : C → Measure Y}
    [∀ c, SFinite (g c)]
    (hf : Measurable f) (hg : Measurable g)
    (hfg : Measurable (fun p : A × C => (f p.1).prod (g p.2)))
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    (hμ : bary P f = μ) (hν : bary Q g = ν) :
    bary (P.prod Q) (fun p => (f p.1).prod (g p.2)) = μ.prod ν := by
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [bary_apply _ hfg (hs.prod ht), ← hμ, ← hν, bary_apply _ hf hs, bary_apply _ hg ht]
  simp only [Measure.prod_prod]
  exact lintegral_prod_mul ((Measure.measurable_coe hs).comp hf).aemeasurable
    ((Measure.measurable_coe ht).comp hg).aemeasurable
lemma bary_rot (P : Measure O) [IsProbabilityMeasure P] (Q : Measure A) [SFinite Q]
    {f : A → Measure Plane} (hf : Measurable f)
    (hr : Measurable (fun p : O × A => (f p.2).map (act p.1)))
    {μ : Measure Plane} [Measure.IsAddHaarMeasure μ] (hμ : bary Q f = μ) :
    bary (P.prod Q) (fun p => (f p.2).map (act p.1)) = μ := by
  ext s hs
  rw [bary_apply _ hr hs]
  have he:Measurable (fun p:O×A=>(f p.2).map (act p.1) s):=(Measure.measurable_coe hs).comp hr
  rw [lintegral_prod _ he.aemeasurable]
  have H (q : O) : (∫⁻ a, (f a).map (act q) s ∂Q) = μ s := by
    simp only [Measure.map_apply (act_meas q) hs]
    rw [← bary_apply Q hf (act_meas q hs), hμ, ← Measure.map_apply (act_meas q) hs,
      normalized q μ]
  simp only [H]
  simp
end
end RV

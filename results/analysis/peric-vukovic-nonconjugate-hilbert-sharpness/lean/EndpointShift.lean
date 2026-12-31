import Positive
import Mathlib.MeasureTheory.Group.Prod
namespace PV
open MeasureTheory MeasureTheory.Measure Set Filter Real
open scoped ENNReal NNReal

theorem tri_shift {k f g : ℝ → ℝ≥0∞}
    (hk : AEMeasurable k volume) (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    tri k f g = ∫⁻ t, k t * ∫⁻ v, f (v-t)*g v := by
  have hpoint (v : ℝ) :
      (∫⁻ u, k (v-u)*f u*g v) = ∫⁻ t, k t*f (v-t)*g v := by
    let ψ : ℝ → ℝ≥0∞ := fun t => k t*f (v-t)*g v
    have hm : AEMeasurable ψ volume :=
      (hk.mul (hf.comp_quasiMeasurePreserving (reflect_preserving v).quasiMeasurePreserving)).mul aemeasurable_const
    have hm' : AEMeasurable ψ (Measure.map (fun x : ℝ => v-x) volume) := by
      rwa [(reflect_preserving v).map_eq]
    have he := lintegral_map' hm' (reflect_preserving v).measurable.aemeasurable
    rw [(reflect_preserving v).map_eq] at he
    simpa [ψ,show ∀ u : ℝ, v-(v-u)=u by intro u;ring] using he.symm
  unfold tri
  simp_rw [hpoint]
  have hfp : AEMeasurable (fun z : ℝ×ℝ => f (z.1-z.2)) ((volume : Measure ℝ).prod volume) :=
    hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub (volume : Measure ℝ) volume)
  have hkp : AEMeasurable (fun z : ℝ×ℝ => k z.2) ((volume : Measure ℝ).prod volume) :=
    hk.comp_quasiMeasurePreserving quasiMeasurePreserving_snd
  have hgp : AEMeasurable (fun z : ℝ×ℝ => g z.1) ((volume : Measure ℝ).prod volume) :=
    hg.comp_quasiMeasurePreserving quasiMeasurePreserving_fst
  have hmm : AEMeasurable (Function.uncurry (fun v t => k t*f (v-t)*g v))
      ((volume : Measure ℝ).prod volume) := (hkp.mul hfp).mul hgp
  rw [lintegral_lintegral_swap hmm]
  apply lintegral_congr
  intro t
  have hm : AEMeasurable (fun v => f (v-t)*g v) volume := by
    have ht := (measurePreserving_add_left (volume : Measure ℝ) (-t)).quasiMeasurePreserving
    have hs : Measure.QuasiMeasurePreserving (fun v : ℝ => v-t) volume volume := by
      simpa [sub_eq_add_neg,add_comm] using ht
    exact (hf.comp_quasiMeasurePreserving hs).mul hg
  rw [← lintegral_const_mul'' (k t) hm]
  apply lintegral_congr
  intro v
  ac_rfl

theorem endpoint_bound {p q : ℝ} (hp : p.HolderConjugate q)
    {k f g : ℝ → ℝ≥0∞} (hk : AEMeasurable k volume)
    (hf : Unit volume p f) (hg : Unit volume q g) :
    tri k f g ≤ lp volume 1 k := by
  rw [tri_shift hk hf.1 hg.1]
  have hh (t : ℝ) : (∫⁻ v, f (v-t)*g v) ≤ 1 := by
    have ht : MeasurePreserving (fun v : ℝ => v-t) volume volume := by
      simpa [sub_eq_add_neg,add_comm] using measurePreserving_add_left (volume : Measure ℝ) (-t)
    have hfm : AEMeasurable (fun v => f (v-t)) volume := hf.1.comp_quasiMeasurePreserving ht.quasiMeasurePreserving
    have hme : AEMeasurable (fun v => (f v)^p) (Measure.map (fun v : ℝ => v-t) volume) := by
      rw [ht.map_eq]
      exact rpow_meas hf.1 p
    have he := lintegral_map' hme ht.measurable.aemeasurable
    rw [ht.map_eq] at he
    have he' : lp volume p (fun v => f (v-t))=1 := by
      unfold lp
      rw [← he]
      exact hf.2
    have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp hfm hg.1
    simp only [one_div] at hho
    change (∫⁻ v, f (v-t)*g v) ≤ lp volume p (fun v => f (v-t))*lp volume q g at hho
    simpa [he',hg.2] using hho
  unfold lp
  simp only [inv_one,ENNReal.rpow_one]
  apply lintegral_mono
  intro t
  change k t * (∫⁻ v, f (v-t)*g v) ≤ k t
  calc
    _ ≤ k t * 1 := by gcongr; exact hh t
    _ = _ := mul_one _

end PV

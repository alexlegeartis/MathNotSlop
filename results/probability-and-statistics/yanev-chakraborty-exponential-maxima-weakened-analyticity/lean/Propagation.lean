import Exponential
import Extend
import Mathlib.MeasureTheory.Function.LocallyIntegrable
open MeasureTheory Set Filter
open scoped Interval
noncomputable section
namespace Maxima

def LocL1 (f : ℝ → ℝ) : Prop :=
  ∀ A : ℝ, 0 ≤ A → IntegrableOn f (Icc 0 A)

/-- Classical local Titchmarsh theorem, as a consequence of Ransford
arXiv:2011.05420v1 Theorem 1.1. R and delta are zero-extended off [0,B].
Since R is positive throughout (0,B), its left support endpoint is zero. -/
def TitchmarshPrior : Prop :=
  ∀ (R Δ : ℝ → ℝ) (B : ℝ), 0 < B →
    Continuous R → (∀ t ∈ Ioo (0:ℝ) B, 0 < R t) →
    IntegrableOn Δ (Icc 0 B) →
    (∀ z ∈ Icc (0:ℝ) B, IntervalIntegrable (fun v => Δ v*R (z-v)) volume 0 z) →
    (∀ᵐ z ∂volume.restrict (Icc (0:ℝ) B), (∫ v in (0:ℝ)..z, Δ v*R (z-v))=0) →
    Δ =ᵐ[volume.restrict (Icc (0:ℝ) B)] (fun _=>0)

theorem local_scale {f : ℝ → ℝ} (hf : LocL1 f) {z d : ℝ} (hz : 0 ≤ z)
    (hd : 0 < d) : IntegrableOn (fun v=>f (d*v)) (Icc (0:ℝ) z) := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ:=volume)
        (f:=f) (mul_nonneg hd.le hz)).mpr (hf _ (mul_nonneg hd.le hz))
  have hi' := hi.comp_mul_left (c:=d)
  rw [zero_div, mul_div_cancel_left₀ z hd.ne'] at hi'
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hz).mp hi'

theorem loc_expo (p a : ℝ) : LocL1 (expo p a) := by
  intro A hA
  exact (expo_cont p a).continuousOn.integrableOn_compact isCompact_Icc

theorem H_expo_pos {p : ℝ} (hp : 0 < p) (a : ℝ) {z : ℝ} (hz : 0 < z) :
    0 < H (expo p a) z :=
  intervalIntegral.intervalIntegral_pos_of_pos ((expo_cont p a).intervalIntegrable _ _)
    (expo_pos hp a) hz

theorem propagation_step (titch : TitchmarshPrior) {m : ℕ} (hm : 1 ≤ m)
    (r : ℕ) {f : ℝ → ℝ} (hf : LocL1 f)
    {p a A : ℝ} (hp : 0 < p) (hA : 0 < A)
    (ident : RawId m (r+1) f) (hlocal : LocalAE f (expo p a) A) :
    LocalAE f (expo p a) ((((m+r+1:ℕ):ℝ)/((m+r:ℕ):ℝ))*A) := by
  let d := m+r+1
  let k := m+r
  let g := expo p a
  let B := A/(k:ℝ)
  let R := fun t => (H g t)^k
  let Δ := fun v => (d:ℝ)*(f ((d:ℝ)*v)-g ((d:ℝ)*v))
  have hk : 1 ≤ k := by omega
  have hkR : 0 < (k:ℝ) := by positivity
  have hdR : 0 < (d:ℝ) := by positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hkB : (k:ℝ)*B=A := by dsimp [B]; field_simp
  have hB' : B ≤ A := by have : 1 ≤ (k:ℝ) := by exact_mod_cast hk
                         nlinarith
  have hg := expo_cont p a
  have hR : Continuous R := (H_cont hg).pow k
  have hRpos (t : ℝ) (ht : t∈Ioo (0:ℝ) B) : 0 < R t := pow_pos (H_expo_pos hp a ht.1) k
  have hfB : IntegrableOn (fun v=>f ((d:ℝ)*v)) (Icc (0:ℝ) B) := local_scale hf hB.le hdR
  have hgB : IntegrableOn (fun v=>g ((d:ℝ)*v)) (Icc (0:ℝ) B) := local_scale (loc_expo p a) hB.le hdR
  have hiΔ : IntegrableOn Δ (Icc (0:ℝ) B) := (hfB.sub hgB).const_mul _
  have hI (z : ℝ) (hz : z∈Icc (0:ℝ) B) :
      IntervalIntegrable (fun v=>Δ v*R (z-v)) volume 0 z :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1).mpr
      ((hiΔ.mono_set (Icc_subset_Icc_right hz.2)).mul_continuousOn
        (hR.comp (continuous_const.sub continuous_id)).continuousOn isCompact_Icc)
  have heq (z : ℝ) (hz : z∈Icc (0:ℝ) B) : (∫ v in (0:ℝ)..z, Δ v*R (z-v))=0 := by
    have Hfg := H_congr hlocal hz.1 (hz.2.trans hB')
    have hrawf := ident z hz.1
    have hrawg := expo_raw m (r+1) p a z hz.1
    have hraw : raw m f (r+1) z = raw m g (r+1) z := by
      rw [hrawf,hrawg,Hfg]
    simp only [raw] at hraw
    have help (v : ℝ) (hv : v∈Icc (0:ℝ) z) :
        raw m f r (z-v)=R (z-v) := by
      have hh : 0 ≤ z-v := sub_nonneg.mpr hv.2
      have hb : (k:ℝ)*(z-v)≤A := calc
        _ ≤ (k:ℝ)*B := mul_le_mul_of_nonneg_left
          ((sub_le_self _ hv.1).trans hz.2) hkR.le
        _ = _ := hkB
      exact (raw_congr hm hlocal r hh hb).trans (expo_raw m r p a _ hh)
    have hhelp' (v : ℝ) (hv : v∈Icc (0:ℝ) z) : raw m g r (z-v)=R (z-v) :=
      expo_raw m r p a _ (sub_nonneg.mpr hv.2)
    have hf' : IntervalIntegrable (fun v => (d:ℝ)*f ((d:ℝ)*v)*R (z-v)) volume 0 z :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1).mpr
        ((show IntegrableOn (fun v => (d:ℝ)*f ((d:ℝ)*v)) (Icc 0 z) volume from (hfB.mono_set (Icc_subset_Icc_right hz.2)).const_mul (d:ℝ)).mul_continuousOn
          (hR.comp (continuous_const.sub continuous_id)).continuousOn isCompact_Icc)
    have hg' : IntervalIntegrable (fun v => (d:ℝ)*g ((d:ℝ)*v)*R (z-v)) volume 0 z :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1).mpr
        ((show IntegrableOn (fun v => (d:ℝ)*g ((d:ℝ)*v)) (Icc 0 z) volume from (hgB.mono_set (Icc_subset_Icc_right hz.2)).const_mul (d:ℝ)).mul_continuousOn
          (hR.comp (continuous_const.sub continuous_id)).continuousOn isCompact_Icc)
    have hrf : (∫ v in (0:ℝ)..z, (d:ℝ)*f ((d:ℝ)*v)*raw m f r (z-v)) =
        ∫ v in (0:ℝ)..z, (d:ℝ)*f ((d:ℝ)*v)*R (z-v) := by
      apply intervalIntegral.integral_congr
      intro v hv; dsimp only
      rw [help v (by simpa [uIcc_of_le hz.1] using hv)]
    have hrg : (∫ v in (0:ℝ)..z, (d:ℝ)*g ((d:ℝ)*v)*raw m g r (z-v)) =
        ∫ v in (0:ℝ)..z, (d:ℝ)*g ((d:ℝ)*v)*R (z-v) := by
      apply intervalIntegral.integral_congr
      intro v hv; dsimp only
      rw [hhelp' v (by simpa [uIcc_of_le hz.1] using hv)]
    change (∫ v in (0:ℝ)..z, (d:ℝ)*f ((d:ℝ)*v)*raw m f r (z-v)) =
        (∫ v in (0:ℝ)..z, (d:ℝ)*g ((d:ℝ)*v)*raw m g r (z-v)) at hraw
    rw [hrf,hrg] at hraw
    have he : (fun v => Δ v*R (z-v)) =
       (fun v => (d:ℝ)*f ((d:ℝ)*v)*R (z-v)-(d:ℝ)*g ((d:ℝ)*v)*R (z-v)) := by ext v; dsimp [Δ]; ring
    rw [he,intervalIntegral.integral_sub hf' hg',hraw,sub_self]
  have hzΔ := titch R Δ B hB hR hRpos hiΔ hI (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz using heq z hz)
  have hzFG : LocalAE (fun x=>f ((d:ℝ)*x)) (fun x=>g ((d:ℝ)*x)) B := by
    filter_upwards [hzΔ] with x hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdR.ne')
  have hs := unscale hdR hzFG
  change LocalAE f g ((d:ℝ)/(k:ℝ)*A)
  convert hs using 1
  dsimp [B]; ring

theorem propagate (titch : TitchmarshPrior) {m : ℕ} (hm : 1 ≤ m)
    (r : ℕ) {f : ℝ → ℝ} (hf : LocL1 f) {p a A : ℝ}
    (hp : 0 < p) (hA : 0 < A) (ident : RawId m (r+1) f)
    (hlocal : LocalAE f (expo p a) A) :
    f =ᵐ[volume.restrict (Ici (0:ℝ))] expo p a := by
  have h : 0 < ((m+r:ℕ):ℝ) := by positivity
  have he : 1 < ((m+r+1:ℕ):ℝ)/((m+r:ℕ):ℝ) := by
    apply (lt_div_iff₀ h).mpr
    push_cast; linarith
  exact globalize hA he hlocal (fun b hb hl => propagation_step titch hm r hf hp hb ident hl)

end Maxima

import Base
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
namespace Sakata
open Set Filter MeasureTheory Real Topology
noncomputable section

lemma pot_integrable {n:ℕ} {K:Set (X n)} (hK:IsCompact K) (ρ:ℝ) (x:X n) :
    IntegrableOn (g ρ x) K :=
  ((g_cont ρ).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
lemma pot_nonneg {n:ℕ} (K:Set (X n)) (ρ:ℝ) (x:X n) : 0≤potential K ρ x :=
  integral_nonneg fun u => (g_pos ρ x u).le
lemma pot_cont {n:ℕ} {K:Set (X n)} (hK:IsCompact K) (ρ:ℝ) : Continuous (potential K ρ) := by
  haveI : IsFiniteMeasure ((volume:Measure (X n)).restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun _:X n => (1:ℝ))
  · exact Eventually.of_forall fun y=>(pot_integrable hK ρ y).aestronglyMeasurable
  · exact Eventually.of_forall fun y=>ae_of_all _ fun u=>by rw [Real.norm_eq_abs,abs_of_pos (g_pos ρ y u)]; exact g_le ρ y u
  · exact integrable_const _
  · exact ae_of_all _ fun u=>((g_cont ρ).comp (continuous_id.prodMk continuous_const)).continuousAt

lemma flip_meas {n:ℕ} : Measurable (flip (n:=n)) := by unfold flip; fun_prop
noncomputable def flipEquiv (n:ℕ) : X n ≃ᵐ X n :=
  { toFun := flip, invFun := flip, left_inv := flip_flip, right_inv := flip_flip,
    measurable_toFun := flip_meas, measurable_invFun := flip_meas }
lemma flip_preserving (n:ℕ) : MeasurePreserving (flipEquiv n) := by
  change MeasurePreserving (Prod.map (id:ℝ→ℝ) (fun x:ℝ × (ℝ × (Fin n→ℝ))=> -x))
  have hr := Measure.measurePreserving_neg (volume:Measure ℝ)
  have hpi : MeasurePreserving (fun x:Fin n→ℝ=>-x) := volume_preserving_pi (f:=fun i:Fin n=>(fun x:ℝ=>-x)) (fun _=>hr)
  exact (MeasurePreserving.id (volume:Measure ℝ)).prod (hr.prod (hr.prod hpi))
lemma g_flip {n:ℕ} (ρ:ℝ) (x u:X n) : g ρ (flip x) (flip u)=g ρ x u := by
  simp [g,← flip_sub,sq_flip]
lemma pot_flip {n:ℕ} {K:Set (X n)} (hK:IsCompact K) (hs:Sym K) (ρ:ℝ) (x:X n) :
    potential K ρ (flip x)=potential K ρ x := by
  unfold potential
  rw [← integral_indicator hK.measurableSet,← integral_indicator hK.measurableSet]
  rw [← (flip_preserving n).integral_comp' (K.indicator (g ρ (flip x)))]
  apply integral_congr_ae
  exact ae_of_all _ fun u=>by
    change K.indicator (g ρ (flip x)) (flip u)=K.indicator (g ρ x) u
    by_cases h:u∈K
    · rw [indicator_of_mem ((hs u).2 h),indicator_of_mem h,g_flip]
    · rw [indicator_of_notMem (fun hh=>h ((hs u).1 hh)),indicator_of_notMem h]

/-- The standard Gaussian-convolution special case of Prékopa's marginal
log-concavity theorem (1973, Theorem 6). The Gaussian and convex-body
indicator are log-concave; the joint integrand is their product after a
linear change of variables. Only midpoint log-concavity is needed. -/
def PrekopaInput : Prop := ∀ n (K:Set (X n)), Body K → ∀ ρ:ℝ, 0<ρ →
  ∀ x y:X n, potential K ρ x * potential K ρ y ≤
    (potential K ρ ((1/2:ℝ) • (x+y)))^2
lemma axis_dom {n:ℕ} (hp:PrekopaInput) {K:Set (X n)} (hK:Body K) (hs:Sym K)
    {ρ:ℝ} (hρ:0<ρ) (x:X n) : potential K ρ x≤potential K ρ (axis n x.1) := by
  have h:=hp n K hK ρ hρ x (flip x)
  rw [pot_flip hK.1 hs,flip_mid] at h
  nlinarith [pot_nonneg K ρ x,pot_nonneg K ρ (axis n x.1)]

def clip (s:ℝ) : ℝ := min 1 (max 0 s)
lemma clip_mem (s:ℝ) : clip s∈Icc (0:ℝ) 1 := ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
lemma clip_dist (s:ℝ) {t:ℝ} (ht:t∈Icc (0:ℝ) 1) : |clip s-t|≤|s-t| := by
  unfold clip
  by_cases h0:s<0
  · rw [max_eq_left h0.le,min_eq_right zero_le_one,zero_sub,abs_neg,abs_of_nonneg ht.1,abs_of_nonpos (by linarith [ht.1] : s-t≤0)]
    linarith
  · rw [max_eq_right (le_of_not_gt h0)]
    by_cases h1:s≤1
    · rw [min_eq_right h1]
    · rw [min_eq_left (le_of_not_ge h1),abs_of_nonneg (by linarith [ht.2] : 0≤1-t),abs_of_nonneg (by linarith [ht.2] : 0≤s-t)]
      linarith
lemma axis_clip {n:ℕ} {K:Set (X n)} (hK:IsCompact K) (hsl:Slab K) (ρ s:ℝ) :
    potential K ρ (axis n s)≤potential K ρ (axis n (clip s)) := by
  apply setIntegral_mono_on (pot_integrable hK ρ _) (pot_integrable hK ρ _) hK.measurableSet
  intro u hu
  rw [axis_factor,axis_factor]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (G_anti (ρ:=ρ) (clip_dist s (hsl u hu)))
      (G_pos _ _).le) (G_pos _ _).le) (Finset.prod_nonneg fun i hi=>(G_pos _ _).le)

lemma full_dom {n:ℕ} (hp:PrekopaInput) {K:Set (X n)} (hK:Body K) (hs:Sym K) (hsl:Slab K)
    {ρ:ℝ} (hρ:0<ρ) (x:X n) : potential K ρ x≤potential K ρ (axis n (clip x.1)) :=
  (axis_dom hp hK hs hρ x).trans (axis_clip hK.1 hsl ρ _)
end
end Sakata

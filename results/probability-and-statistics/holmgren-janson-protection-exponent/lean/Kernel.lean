import Bracket
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory Set
noncomputable section
namespace HJ
def conv (f g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Icc 0 t, f s * g (t-s)
structure Density (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ s≥0, 0≤f s
  le_one : ∀ s≥0, f s≤1
  integrable : IntegrableOn f (Ici 0)
  mass : (∫ s in Ici 0, f s) = 1

lemma ae_on_Icc {t : ℝ} {p : ℝ → Prop} (hp : ∀ s∈Icc 0 t, p s) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), p s :=
  (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hp)

lemma conv_le {f g : ℝ → ℝ} (hf : Density f) (hg : Measurable g)
    {t M : ℝ} (hM : 0≤M)
    (hbound : ∀ u, 0≤u → u≤t → 0≤g u ∧ g u≤M) :
    conv f g t≤M := by
  let I := Icc (0:ℝ) t
  have hsub : I⊆Ici 0 := fun _ h => h.1
  have hfc := hf.integrable.mono_set hsub
  have hgi : IntegrableOn (fun s => f s*M) I := hfc.mul_const M
  have hg1 : Measurable (fun s => f s*g (t-s)) := hf.meas.mul (hg.comp (measurable_const.sub measurable_id))
  have hb : ∀ s∈Icc 0 t, 0≤f s*g (t-s) ∧ f s*g (t-s)≤f s*M := by
    intro s hs
    have H := hbound (t-s) (by linarith [hs.2]) (by linarith [hs.1])
    exact ⟨mul_nonneg (hf.nonneg s hs.1) H.1, mul_le_mul_of_nonneg_left H.2 (hf.nonneg s hs.1)⟩
  have hi : IntegrableOn (fun s => f s*g (t-s)) I :=
    hgi.mono_nonneg hg1.aestronglyMeasurable (ae_on_Icc fun s hs => (hb s hs).1)
      (ae_on_Icc fun s hs => (hb s hs).2)
  calc
    conv f g t ≤ ∫ s in I, f s*M :=
      setIntegral_mono_on hi hgi measurableSet_Icc (fun s hs => (hb s hs).2)
    _ = (∫ s in I, f s)*M := integral_mul_const M f
    _ ≤ 1*M := by
      apply mul_le_mul_of_nonneg_right _ hM
      rw [←hf.mass]
      exact setIntegral_mono_set hf.integrable
        ((ae_restrict_iff' measurableSet_Ici).2 (Filter.Eventually.of_forall hf.nonneg))
        (Filter.Eventually.of_forall hsub)
    _ = M := one_mul M

lemma conv_exp {f g : ℝ → ℝ} (hf : Density f) (hg : Measurable g)
    {t C lam : ℝ} (hC : 0≤C) (hlam : 0<lam)
    (hbound : ∀ u, 0≤u → u≤t → 0≤g u ∧ g u≤C*Real.exp (lam*u)) :
    conv f g t ≤ (C/lam)*Real.exp (lam*t) := by
  let I := Icc (0:ℝ) t
  let u : ℝ → ℝ := fun s => Real.exp ((-lam)*s)
  have hsub : I⊆Ici 0 := fun _ h => h.1
  have hu : IntegrableOn u (Ici 0) := (integrableOn_Ici_iff_integrableOn_Ioi).2
    (integrableOn_exp_mul_Ioi (by linarith : -lam<0) 0)
  have huc := hu.mono_set hsub
  have hg1 : Measurable (fun s => f s*g (t-s)) := hf.meas.mul (hg.comp (measurable_const.sub measurable_id))
  have hmajor : ∀ s∈Icc 0 t, 0≤f s*g (t-s) ∧ f s*g (t-s)≤(C*Real.exp (lam*t))*u s := by
    intro s hs
    have H := hbound (t-s) (by linarith [hs.2]) (by linarith [hs.1])
    refine ⟨mul_nonneg (hf.nonneg s hs.1) H.1, ?_⟩
    calc
      f s*g (t-s) ≤ 1*g (t-s) := mul_le_mul_of_nonneg_right (hf.le_one s hs.1) H.1
      _ = g (t-s) := one_mul _
      _ ≤ C*Real.exp (lam*(t-s)) := H.2
      _ = (C*Real.exp (lam*t))*u s := by dsimp [u]; rw [show lam*(t-s)=lam*t+(-lam)*s by ring,Real.exp_add]; ring
  have hgi : IntegrableOn (fun s => (C*Real.exp (lam*t))*u s) I :=
    huc.const_mul _
  have hi : IntegrableOn (fun s => f s*g (t-s)) I :=
    hgi.mono_nonneg hg1.aestronglyMeasurable (ae_on_Icc fun s hs => (hmajor s hs).1)
      (ae_on_Icc fun s hs => (hmajor s hs).2)
  have hmass : (∫ s in Ici (0:ℝ), u s) = 1/lam := by
    rw [integral_Ici_eq_integral_Ioi]
    dsimp [u]
    rw [integral_exp_mul_Ioi (by linarith : -lam<0)]
    simp
  calc
    conv f g t ≤ ∫ s in I, (C*Real.exp (lam*t))*u s :=
      setIntegral_mono_on hi hgi measurableSet_Icc (fun s hs => (hmajor s hs).2)
    _ = (C*Real.exp (lam*t))*(∫ s in I, u s) := integral_const_mul _ _
    _ ≤ (C*Real.exp (lam*t))*(1/lam) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [←hmass]
      exact setIntegral_mono_set hu
        (Filter.Eventually.of_forall fun s => le_of_lt (Real.exp_pos _))
        (Filter.Eventually.of_forall hsub)
    _ = (C/lam)*Real.exp (lam*t) := by ring

structure Recurrence (m : ℕ) (f : ℝ → ℝ) (h : ℕ → ℝ → ℝ) : Prop where
  hm : 2≤m
  density : Density f
  measurable : ∀ j, Measurable (h j)
  nonneg : ∀ j t, 0≤t → 0≤h j t
  sum_le_one : ∀ j t, 0≤t → h j t + Real.exp (-t)≤1
  step : ∀ j t, 0≤t → h (j+1) t = conv f (fun u => bracket m (h j u) (Real.exp (-u))) t

lemma Recurrence.le_one {m f h} (R : Recurrence m f h) (j : ℕ) {t : ℝ} (ht : 0≤t) :
    h j t≤1 := by linarith [R.sum_le_one j t ht, Real.exp_pos (-t)]

lemma Recurrence.kernel_meas {m f h} (R : Recurrence m f h) (j : ℕ) :
    Measurable (fun u => bracket m (h j u) (Real.exp (-u))) := by
  unfold bracket
  have hj := R.measurable j
  fun_prop

lemma Recurrence.small_exp {m f h} (R : Recurrence m f h) {lam : ℝ} (hlam : 0<lam) :
    ∀ j t, 0≤t → h j t≤((m:ℝ)/lam)^j*Real.exp (lam*t) := by
  intro j
  induction j with
  | zero =>
    intro t ht
    simpa using le_trans (R.le_one 0 ht) (Real.one_le_exp (by positivity : 0≤lam*t))
  | succ j ih =>
    intro t ht
    rw [R.step j t ht]
    have H := conv_exp R.density (R.kernel_meas j)
      (t:=t) (C:=(m:ℝ)*((m:ℝ)/lam)^j) (by positivity) hlam
      (fun u hu hut => ⟨bracket_nonneg m (R.nonneg j u hu) (le_of_lt (Real.exp_pos _)),
        le_trans (bracket_linear m (R.nonneg j u hu) (le_of_lt (Real.exp_pos _)) (R.sum_le_one j u hu))
         (by nlinarith only [mul_le_mul_of_nonneg_left (ih u hu) (by positivity : 0≤(m:ℝ))])⟩)
    apply H.trans_eq
    rw [pow_succ]
    ring
end HJ

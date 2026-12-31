import Young
namespace PV
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal

def KernelOK (s : ℝ) (K : Kernel) : Prop :=
  Homogeneous s K ∧ AEMeasurable (K 1) posVol ∧
  ¬ (K 1 =ᵐ[posVol] 0) ∧
  ∀ a : ℝ, 1-s<a → a<1 → moment K a ≠ ∞

def Params (p q s A1 A2 : ℝ) : Prop :=
  1<p ∧ 1<q ∧ 1<p⁻¹+q⁻¹ ∧ 0<s ∧
  (1-s)/conj p < A1 ∧ A1<1/conj p ∧
  (1-s)/conj q < A2 ∧ A2<1/conj q ∧
  conj p*A1+conj q*A2=2-s

theorem h_norm_eq {K : Kernel} {p q A2 : ℝ} (hp : 1<p) (hq : 1<q)
    (hs : 1<p⁻¹+q⁻¹) :
    lp volume (rr p q) (h K (lam p q) (alpha q A2)) =
      (moment K (alpha q A2))^(lam p q) :=
  moment_h_norm (lam_range hp hq hs).1

theorem h_nonzero {K : Kernel} {l a : ℝ} (hl : 0<l)
    (hm : AEMeasurable (K 1) posVol) (hn : ¬ (K 1 =ᵐ[posVol] 0)) :
    lp volume l⁻¹ (h K l a) ≠ 0 := by
  intro hz
  have he := lp_zero_ae (by positivity : 0<l⁻¹) (h_meas K hm) hz
  have hzero : (fun t => K 1 (Real.exp t)) =ᵐ[(volume : Measure ℝ)] 0 := by
    filter_upwards [he] with t ht
    change (K 1 (Real.exp t))^l * e ((l*(1-a))*t)=0 at ht
    rcases mul_eq_zero.mp ht with hh | hh
    · rcases ENNReal.rpow_eq_zero_iff.mp hh with h0 | h0
      · exact h0.1
      · linarith [h0.2]
    · exact False.elim (e_ne_zero _ hh)
  have hc := log_qmp.ae_eq hzero
  apply hn
  filter_upwards [hc,ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioi] with x hx hpos
  change 0<x at hpos
  change K 1 (Real.exp (Real.log x)) = 0 at hx
  rwa [Real.exp_log hpos] at hx

theorem KernelOK.good_h {K : Kernel} {p q s A1 A2 : ℝ}
    (hk : KernelOK s K) (hp : Params p q s A1 A2) :
    Good volume (rr p q) (h K (lam p q) (alpha q A2)) ∧
    lp volume (rr p q) (h K (lam p q) (alpha q A2)) ≠ 0 := by
  rcases hk with ⟨kh,km,kn,kf⟩
  rcases hp with ⟨hp,hq,hl,hs,h1,h2,h3,h4,hr⟩
  have hla := lam_range hp hq hl
  have hal := alpha_range hq h3 h4
  refine ⟨⟨h_meas K km,?_⟩,h_nonzero hla.1 km kn⟩
  rw [h_norm_eq hp hq hl]
  exact (ENNReal.rpow_lt_top_of_nonneg hla.1.le (kf _ hal.1 hal.2)).ne

-- Positive-half-line unit balls express exactly the original weighted norms.
def XUnit (p q s A1 A2 : ℝ) (f : ℝ → ℝ≥0∞) : Prop :=
  AEMeasurable f posVol ∧ normX p q s A1 A2 f = 1
def YUnit (p q s A1 A2 : ℝ) (g : ℝ → ℝ≥0∞) : Prop :=
  AEMeasurable g posVol ∧ normY p q s A1 A2 g = 1

noncomputable def originalBest (p q s A1 A2 : ℝ) (K : Kernel) : ℝ≥0∞ :=
  sSup {z | ∃ f g, XUnit p q s A1 A2 f ∧ YUnit p q s A1 A2 g ∧
    z=bilinear K (lam p q) f g}

theorem originalBest_eq {K : Kernel} {p q s A1 A2 : ℝ}
    (hk : Homogeneous s K) (hp : Params p q s A1 A2) :
    originalBest p q s A1 A2 K = best p q (h K (lam p q) (alpha q A2)) := by
  rcases hp with ⟨hp,hq,hl,hs,h1,h2,h3,h4,hr⟩
  have hp0 : 0<p := by linarith
  have hq0 : 0<q := by linarith
  unfold originalBest best
  congr 1
  ext z
  constructor
  · rintro ⟨f,g,hf,hg,hz⟩
    refine ⟨T (ax p q s A1 A2) f,T (ay p q s A1 A2) g,
      ⟨T_meas _ hf.1,?_⟩,⟨T_meas _ hg.1,?_⟩,?_⟩
    · rw [← normX_eq hp0,hf.2]
    · rw [← normY_eq hq0,hg.2]
    · exact hz.trans (original_reduction hp hq hl hr hk f g)
  · rintro ⟨F,G,hF,hG,hz⟩
    let f := U (ax p q s A1 A2) F
    let g := U (ay p q s A1 A2) G
    have hTF : T (ax p q s A1 A2) f = F := TU _ _
    have hTG : T (ay p q s A1 A2) g = G := TU _ _
    refine ⟨f,g,⟨U_meas _ hF.1,?_⟩,⟨U_meas _ hG.1,?_⟩,?_⟩
    · rw [normX_eq hp0,hTF,hF.2]
    · rw [normY_eq hq0,hTG,hG.2]
    · rw [original_reduction hp hq hl hr hk,hTF,hTG]
      exact hz

noncomputable def L (p q A2 : ℝ) (K : Kernel) : ℝ≥0∞ :=
  (moment K (alpha q A2))^(lam p q)

theorem exact_sharp_bound (Y : SharpYoungTheorem) {K : Kernel} {p q s A1 A2 : ℝ}
    (hk : KernelOK s K) (hp : Params p q s A1 A2) :
    originalBest p q s A1 A2 K ≤ ENNReal.ofReal (factor p q) * L p q A2 K ∧
    ENNReal.ofReal (factor p q) * L p q A2 K < L p q A2 K := by
  have ⟨hg,hn⟩ := hk.good_h hp
  have he := h_norm_eq (K:=K) (A2:=A2) hp.1 hp.2.1 hp.2.2.1
  rw [originalBest_eq hk.1 hp, L,← he]
  exact best_rr_strict Y hp.1 hp.2.1 hp.2.2.1 hg hn

theorem fixed_equality (Y : SharpYoungTheorem) (KS : ConvolutionTheorem)
    {K : Kernel} {p q s A1 A2 : ℝ} (hk : KernelOK s K) (hp : Params p q s A1 A2) :
    originalBest p q s A1 A2 K = ENNReal.ofReal (factor p q) * L p q A2 K ↔
      Gaussian (h K (lam p q) (alpha q A2)) := by
  have ⟨hg,hn⟩ := hk.good_h hp
  rw [originalBest_eq hk.1 hp,L,← h_norm_eq hp.1 hp.2.1 hp.2.2.1]
  exact best_gaussian_iff Y KS (admissible_rr hp.1 hp.2.1 hp.2.2.1) hg hn

theorem fixed_attained (KS : ConvolutionTheorem)
    {K : Kernel} {p q s A1 A2 : ℝ} (hk : KernelOK s K) (hp : Params p q s A1 A2) :
    ∃ f g, XUnit p q s A1 A2 f ∧ YUnit p q s A1 A2 g ∧
      bilinear K (lam p q) f g = originalBest p q s A1 A2 K := by
  have ⟨hgood,_⟩ := hk.good_h hp
  obtain ⟨F,G,hF,hG,he⟩ := best_attained KS (admissible_rr hp.1 hp.2.1 hp.2.2.1) hgood
  rcases hp with ⟨hp,hq,hl,hs,h1,h2,h3,h4,hr⟩
  have hp' : 0<p := by linarith
  have hq' : 0<q := by linarith
  have hpfull : Params p q s A1 A2 := ⟨hp,hq,hl,hs,h1,h2,h3,h4,hr⟩
  let f := U (ax p q s A1 A2) F
  let g := U (ay p q s A1 A2) G
  have hTF : T (ax p q s A1 A2) f = F := TU _ _
  have hTG : T (ay p q s A1 A2) g = G := TU _ _
  refine ⟨f,g,⟨U_meas _ hF.1,?_⟩,⟨U_meas _ hG.1,?_⟩,?_⟩
  · rw [normX_eq hp',hTF,hF.2]
  · rw [normY_eq hq',hTG,hG.2]
  · rw [original_reduction hp hq hl hr hk.1,hTF,hTG,he,originalBest_eq hk.1 hpfull]

-- The optimal normalized constant is also the least valid bound on all
-- finite-norm measurable functions, including zero norm.
theorem original_global_bound {K : Kernel} {p q s A1 A2 : ℝ}
    (hk : Homogeneous s K) (hp : Params p q s A1 A2)
    {f g : ℝ → ℝ≥0∞} (hf : AEMeasurable f posVol) (hg : AEMeasurable g posVol)
    (hfn : normX p q s A1 A2 f ≠ ∞) (hgn : normY p q s A1 A2 g ≠ ∞) :
    bilinear K (lam p q) f g ≤ originalBest p q s A1 A2 K *
      normX p q s A1 A2 f * normY p q s A1 A2 g := by
  have hp0 : 0<p := by have := hp.1;linarith
  have hq0 : 0<q := by have := hp.2.1;linarith
  have hhf : Good volume p (T (ax p q s A1 A2) f) := ⟨T_meas _ hf,by rwa [← normX_eq hp0]⟩
  have hhg : Good volume q (T (ay p q s A1 A2) g) := ⟨T_meas _ hg,by rwa [← normY_eq hq0]⟩
  rcases hp with ⟨hp,hq,hl,hs,h1,h2,h3,h4,hr⟩
  have hpfull : Params p q s A1 A2 := ⟨hp,hq,hl,hs,h1,h2,h3,h4,hr⟩
  rw [original_reduction hp hq hl hr hk,originalBest_eq hk hpfull,normX_eq hp0,normY_eq hq0]
  exact best_global hp0 hq0 _ hhf hhg

theorem least_constant {K : Kernel} {p q s A1 A2 : ℝ} {M : ℝ≥0∞}
    (hh : ∀ f g, AEMeasurable f posVol → AEMeasurable g posVol →
      normX p q s A1 A2 f ≠ ∞ → normY p q s A1 A2 g ≠ ∞ →
      bilinear K (lam p q) f g ≤ M * normX p q s A1 A2 f * normY p q s A1 A2 g) :
    originalBest p q s A1 A2 K ≤ M := by
  apply sSup_le
  rintro z ⟨f,g,hf,hg,rfl⟩
  have hh' := hh f g hf.1 hg.1 (by rw [hf.2];simp) (by rw [hg.2];simp)
  simpa [hf.2,hg.2] using hh'

end PV

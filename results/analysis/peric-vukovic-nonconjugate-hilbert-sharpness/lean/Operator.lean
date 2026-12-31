import Original
namespace PV
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal

noncomputable def weightedOp (K : Kernel) (l : ℝ) (f : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (K x y)^l * f x ∂posVol

noncomputable def normOutput (p q s A1 A2 : ℝ) (v : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  lp posVol (conj q) (fun y => powE y (-wY p s A1 A2)*v y)

theorem weightedOp_reduction {K : Kernel} {s l a b al : ℝ}
    (hK : Homogeneous s K) (hl : 0<l) (hab : a+b=2-s*l) (hb : 1-b=l*(1-al))
    (f : ℝ → ℝ≥0∞) :
    T (1-b) (weightedOp K l f) = conv (h K l al) (T a f) := by
  ext v
  unfold T weightedOp conv
  rw [exp_int, ← lintegral_const_mul' _ _ (e_ne_top _)]
  apply lintegral_congr
  intro u
  change e ((1-b)*v) * (e u * ((K (Real.exp u) (Real.exp v))^l * f (Real.exp u))) =
    h K l al (v-u) * (e (a*u)*f (Real.exp u))
  rw [homogeneous_exp hK,ENNReal.mul_rpow_of_nonneg _ _ hl.le,e_rpow]
  unfold h
  have he : (1-b)*v+u+l*(-s*u) = l*(1-al)*(v-u)+a*u := by
    rw [← hb]
    have hs : s*l=2-(a+b) := by linarith
    calc
      _ = (1-b)*v+u-s*l*u := by ring
      _ = _ := by rw [hs];ring
  calc
    _ = e ((1-b)*v+u+l*(-s*u)) * ((K 1 (Real.exp (v-u)))^l * f (Real.exp u)) := by
      rw [e_add,e_add];ac_rfl
    _ = _ := by rw [he,e_add];ac_rfl

theorem normOutput_eq {p q s A1 A2 : ℝ} (hq : 1<q) (v : ℝ → ℝ≥0∞) :
    normOutput p q s A1 A2 v = lp volume (conj q) (T (1-ay p q s A1 A2) v) := by
  have hc : 0<conj q := by have := conj_range hq;linarith
  unfold normOutput
  rw [show -wY p s A1 A2 = 1-ay p q s A1 A2-(conj q)⁻¹ by
    unfold ay wY;rw [conj_inv,conj_inv];ring]
  exact lp_transform _ _ hc _

theorem normOutput_reduction {K : Kernel} {p q s A1 A2 : ℝ}
    (hk : Homogeneous s K) (hp : Params p q s A1 A2) (f : ℝ → ℝ≥0∞) :
    normOutput p q s A1 A2 (weightedOp K (lam p q) f) =
     lp volume (conj q) (conv (h K (lam p q) (alpha q A2)) (T (ax p q s A1 A2) f)) := by
  rcases hp with ⟨hp,hq,hl,hs,h1,h2,h3,h4,hr⟩
  rw [normOutput_eq hq,weightedOp_reduction hk (lam_range hp hq hl).1 (sum_a p q s A1 A2) (ay_relation hp hq hr)]

theorem conv_scale (k f : ℝ → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    conv k (fun x => c*f x) = fun v => c*conv k f v := by
  funext v
  unfold conv
  rw [← lintegral_const_mul' _ _ hc]
  apply lintegral_congr
  intro u
  change k (v-u)*(c*f u)=c*(k (v-u)*f u)
  ac_rfl

theorem conv_zero_f (k : ℝ → ℝ≥0∞) {f : ℝ → ℝ≥0∞} (hf : f =ᵐ[volume] 0) :
    conv k f = 0 := by
  funext v
  unfold conv
  calc
    _ = ∫⁻ u : ℝ, (0:ℝ≥0∞) := by
      apply lintegral_congr_ae
      filter_upwards [hf] with u hu
      simp [hu]
    _ = _ := by simp

theorem conv_unit_le_best (KS : ConvolutionTheorem) {p q r : ℝ} {k f : ℝ → ℝ≥0∞}
    (hp : Admissible p q r) (hk : Good volume r k) (hf : Unit volume p f) :
    lp volume (conj q) (conv k f) ≤ best p q k := by
  have hv := KS.closure p q r hp k f hk hf
  obtain ⟨g,hg,he⟩ := norming_dual hp.2.1 hv
  have hq0 : 0<q := by have := hp.2.1;linarith
  rw [← he, ← tri_conv (finite_ae hq0 hg.good)]
  exact tri_le_best hf hg

theorem conv_global_le_best (KS : ConvolutionTheorem) {p q r : ℝ}
    {k f : ℝ → ℝ≥0∞} (hp : Admissible p q r) (hk : Good volume r k)
    (hf : Good volume p f) :
    lp volume (conj q) (conv k f) ≤ best p q k*lp volume p f := by
  have hp0 : 0<p := by have := hp.1;linarith
  have hq0 : 0<conj q := by have := conj_range hp.2.1;linarith
  by_cases hn : lp volume p f=0
  · rw [conv_zero_f k (lp_zero_ae hp0 hf.1 hn),hn]
    simp [lp,ENNReal.zero_rpow_of_pos hq0,ENNReal.zero_rpow_of_pos (show 0<(conj q)⁻¹ by positivity)]
  have he : conv k f = fun v => lp volume p f * conv k (normal volume p f) v := by
    rw [← conv_scale k (normal volume p f) hf.2]
    congr 1
    funext x
    exact (unnormal hn hf.2 x).symm
  rw [he,lp_scale hq0 _ hf.2,mul_comm]
  gcongr
  exact conv_unit_le_best KS hp hk (normal_unit hp0 hf hn)

theorem original_operator_bound (KS : ConvolutionTheorem)
    {K : Kernel} {p q s A1 A2 : ℝ} (hk : KernelOK s K) (hp : Params p q s A1 A2)
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f posVol) (hfn : normX p q s A1 A2 f ≠ ∞) :
    normOutput p q s A1 A2 (weightedOp K (lam p q) f) ≤
      originalBest p q s A1 A2 K * normX p q s A1 A2 f := by
  have hp0 : 0<p := by have := hp.1;linarith
  have ⟨hgood,_⟩ := hk.good_h hp
  have hhf : Good volume p (T (ax p q s A1 A2) f) := ⟨T_meas _ hf,by rwa [← normX_eq hp0]⟩
  rw [normOutput_reduction hk.1 hp,originalBest_eq hk.1 hp,normX_eq hp0]
  exact conv_global_le_best KS (admissible_rr hp.1 hp.2.1 hp.2.2.1) hgood hhf

theorem original_operator_attained (KS : ConvolutionTheorem)
    {K : Kernel} {p q s A1 A2 : ℝ} (hk : KernelOK s K) (hp : Params p q s A1 A2) :
    ∃ f, XUnit p q s A1 A2 f ∧
       normOutput p q s A1 A2 (weightedOp K (lam p q) f) = originalBest p q s A1 A2 K := by
  have ⟨hgood,_⟩ := hk.good_h hp
  have hp0 : 0<p := by have := hp.1; linarith
  obtain ⟨F,G,hF,hG,he⟩ := best_attained KS (admissible_rr hp.1 hp.2.1 hp.2.2.1) hgood
  let f := U (ax p q s A1 A2) F
  have hTF : T (ax p q s A1 A2) f = F := TU _ _
  have hx : XUnit p q s A1 A2 f := by
    refine ⟨U_meas _ hF.1,?_⟩
    rw [normX_eq hp0,hTF,hF.2]
  refine ⟨f,hx,?_⟩
  have hle := original_operator_bound KS hk hp hx.1 (by rw [hx.2];simp)
  rw [hx.2,mul_one] at hle
  apply le_antisymm hle
  rw [normOutput_reduction hk.1 hp,hTF,originalBest_eq hk.1 hp,← he]
  have hq0 : 0<q := by have := hp.2.1;linarith
  rw [tri_conv (finite_ae hq0 hG.good)]
  exact dual_bound hp.2.1 (KS.closure _ _ _ (admissible_rr hp.1 hp.2.1 hp.2.2.1) _ _ hgood hF).1 hG

end PV

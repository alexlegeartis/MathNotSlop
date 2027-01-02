import Shape
import Contact
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Metric MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace NP
theorem derivative_decrease {f : ℝ → ℝ} {a ε : ℝ} (hd : HasDerivAt f a 0)
    (ha : a < 0) (hε : 0 < ε) : ∃ t, 0 < t ∧ t < ε ∧ f t < f 0 := by
  have htend := hd.tendsto_slope
  have hneg : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), slope f 0 t < 0 :=
    htend.eventually (eventually_lt_nhds ha)
  have hsub : Ioi (0:ℝ) ⊆ {0}ᶜ := by intro x hx; exact ne_of_gt hx
  have hneg' := hneg.filter_mono (nhdsWithin_mono (0:ℝ) hsub)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < ε :=
    (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht',hn⟩ := (hpos.and (hsmall.and hneg')).exists
  exact ⟨t,ht,ht',(slope_neg_iff_of_le ht.le).1 hn⟩

theorem bump_decrease (sa : SurfaceAreaFacts) (fv : LocalFirstVariation)
    {K : Set V} {N : V → V} (hK : GoodBody K) (hN : NormalData K N)
    (h0 : (0 : V) ∈ frontier K) {p : V} (hp : p ∈ frontier K)
    (hp0 : p ≠ 0) (hn : coeff N p < 0) :
    ∃ M : Set V, GoodBody M ∧ K ⊆ M ∧ (0 : V) ∈ frontier M ∧ Fsurf M < Fsurf K := by
  obtain ⟨_,hpatch,hi⟩ := sa K hK
  have hcont := coeff_cont_at hN hp hp0
  have hneg : {x | coeff N x < 0} ∈ 𝓝 p := hcont.eventually_lt continuousAt_const hn
  have hne : ({0}ᶜ : Set V) ∈ 𝓝 p := isClosed_singleton.isOpen_compl.mem_nhds hp0
  obtain ⟨O,hO,hopen,hpO⟩ := _root_.mem_nhds_iff.1 (inter_mem hneg hne)
  have hOO : O ⊆ ({0}ᶜ : Set V) := fun x hx => (hO hx).2
  obtain ⟨φ,hφsupp,hφcomp,hφsm,hφrange,hφp⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hopen.mem_nhds hpO)
  have hφnn (x : V) : 0 ≤ φ x := (hφrange ⟨x,rfl⟩).1
  have hφ0 : φ 0 = 0 := by
    by_contra h
    have hh := hOO (hφsupp (subset_tsupport _ (show (0:V) ∈ Function.support φ from h)))
    simpa using hh
  have hw : Integrable weight (area K) := by
    change Integrable (fun x : V => ‖x‖⁻¹) (area K)
    simpa only [dist_zero_left] using hi (0:V)
  obtain ⟨hI,ε,hε,M,hM,gM,nM,hD⟩ :=
    fv K N φ weight O hK hN hφsm hφcomp hφnn hopen hφsupp
      (weight_smooth.mono hOO) hw
  let ψ : V → ℝ := fun x => -(φ x * coeff N x)
  have hψint : Integrable ψ (area K) := by
    unfold ψ
    exact hI.neg
  have hψnn (x : V) : 0 ≤ ψ x := by
    by_cases hz : φ x = 0
    · simp [ψ,hz]
    · have hnx : coeff N x < 0 := (hO (hφsupp (subset_tsupport _ hz))).1
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hφnn x) hnx.le)
  have hψp : 0 < ψ p := by simpa [ψ,hφp] using neg_pos.mpr hn
  have hψc : ContinuousAt ψ p := (hφsm.continuous.continuousAt.mul hcont).neg
  have hps : Function.support ψ ∈ 𝓝 p := by
    filter_upwards [hψc.eventually (eventually_gt_nhds hψp)] with x hx
    exact ne_of_gt hx
  obtain ⟨U,hU,hUo,hpU⟩ := _root_.mem_nhds_iff.1 hps
  have harea : 0 < area K (Function.support ψ) := lt_of_lt_of_le
    (hpatch p hp U hUo hpU) (measure_mono hU)
  have hIpos := (integral_pos_iff_support_of_nonneg hψnn hψint).2 harea
  have hIneg : (∫ x, φ x * coeff N x ∂area K) < 0 := by
    unfold ψ at hIpos
    rw [integral_neg] at hIpos
    exact neg_pos.mp hIpos
  have hD' : HasDerivAt (fun t => Fsurf (M t))
    (∫ x, φ x * coeff N x ∂area K) 0 := by
    simpa only [Fsurf_eq,coeff] using hD
  obtain ⟨t,ht,htε,hlt⟩ := derivative_decrease hD' hIneg hε
  obtain ⟨hgood,hfix⟩ := gM t (by rwa [abs_of_pos ht])
  exact ⟨M t,hgood,nM t ht.le htε,hfix 0 h0 hφ0,by simpa only [hM] using hlt⟩

theorem dilate_nested_contact {K M : Set V} (hK : GoodBody K) (hM : GoodBody M)
    (hsub : K ⊆ M) (h0 : (0:V) ∈ frontier K) (h0M : (0:V) ∈ frontier M)
    {s : ℝ} (hs : 1 < s) : K ⊆ dilate s M ∧ frontier K ∩ frontier (dilate s M) = {0} := by
  obtain ⟨hsu,hcontact⟩ := unique_contact hM.1 hM.2.2.1 h0M hs
  change M ⊆ dilate s M at hsu
  change frontier M ∩ frontier (dilate s M) = {0} at hcontact
  refine ⟨hsub.trans hsu,?_⟩
  ext x
  constructor
  · intro hx
    have hcl : x ∈ closure M := by
      apply subset_closure
      apply hsub
      exact hK.1.isClosed.closure_eq ▸ hx.1.1
    have hb : x ∈ frontier M := ⟨hcl, fun hi => hx.2.2 (interior_mono hsu hi)⟩
    rw [← hcontact]
    exact ⟨hb,hx.2⟩
  · intro hx
    have hx0 : x = 0 := hx
    subst x
    have h : (0:V) ∈ frontier M ∩ frontier (dilate s M) := by rw [hcontact]; simp
    exact ⟨h0,h.2⟩

theorem choose_scale {a b : ℝ} (h : a < b) : ∃ s > 1, s * a < b := by
  let d := (b-a)/(2*(1+|a|))
  have hd : 0 < 2*(1+|a|) := by positivity
  have hp : 0 < d := div_pos (sub_pos.mpr h) hd
  refine ⟨1+d,by linarith,?_⟩
  have he : d*(2*(1+|a|)) = b-a := div_mul_cancel₀ _ hd.ne'
  have ha : a < 2*(1+|a|) := by linarith [le_abs_self a, abs_nonneg a]
  have hlt := mul_lt_mul_of_pos_left ha hp
  nlinarith

theorem problem149 (eg : EllipsoidGeometry) (sa : SurfaceAreaFacts)
    (fv : LocalFirstVariation) (sc : ScaleSurface) : Q149 := by
  let K := ellipsoid north 3 3 1
  let N := ellNormal north 3 3 1
  obtain ⟨hK,hN,hfront,hNtop,hdiv⟩ := eg north 3 3 1 (by norm_num) (by norm_num) (by norm_num)
  change GoodBody K at hK
  change NormalData K N at hN
  change frontier K = _ at hfront
  rw [← top_eq] at hNtop hdiv
  change N top = north at hNtop
  change divergence N top = _ at hdiv
  have hp : top ∈ frontier K := by rw [hfront]; norm_num [ellForm,top,north]
  have h0 : (0:V) ∈ frontier K := by rw [hfront]; norm_num [ellForm,north]
  have hneg : coeff N top < 0 := by
    rw [coeff,weight,norm_top,hdiv,hNtop,top_weight_deriv]
    norm_num
  obtain ⟨M,hM,hsub,h0M,hd⟩ := bump_decrease sa fv hK hN h0 hp top_ne_zero hneg
  obtain ⟨s,hs,hlt⟩ := choose_scale hd
  obtain ⟨hL,hF⟩ := sc M s hM (by linarith)
  obtain ⟨hsu,hct⟩ := dilate_nested_contact hK hM hsub h0 h0M hs
  exact ⟨K,dilate s M,hK,hL,hsu,hct,hF.trans_lt hlt⟩
end NP

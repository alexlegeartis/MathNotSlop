import Parabolic
import Transport
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Regular
open Complex MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace WAT
noncomputable section

-- Classical singular Poisson divergence, e.g. Pichler (2013) Thm 2.2.4,
-- PDF p18 (printed p17). This is only the singular-measure theorem, in
-- real angular coordinates; the restriction/monotonicity step is proved.
def SingularPoisson : Prop := ∀ ν:Measure ℝ, IsFiniteMeasure ν → ν anglesᶜ=0 → ν ⟂ₘ volume →
  ∀ᵐ t∂ν, Tendsto (fun n=>∫ s,poisson (w n t) s ∂ν) atTop atTop

-- Luzin--Privalov angular uniqueness, 1925, Chap. II; applies to arbitrary
-- holomorphic functions, not only bounded ones or radial limits.
def Privalov : Prop := ∀ f:ℂ→ℂ, DifferentiableOn ℂ f disk → ∀ K:Set ℝ, IsCompact K → 0<volume K →
  (∀ t∈K, Angular f (cis t) 0) → ∀ z∈disk, f z=0

theorem poisson_nonneg {z:ℂ} (hz:z∈disk) (s:ℝ) : 0≤poisson z s := by
  unfold poisson
  exact div_nonneg (by nlinarith [disk_mem.1 hz,norm_nonneg z]) (sq_nonneg _)

theorem poisson_integrable {μ:Measure ℝ} [IsFiniteMeasure μ] (hs:μ anglesᶜ=0) {z:ℂ} (hz:z∈disk) :
  Integrable (poisson z) μ := by
  apply integrable_compact_real _ hs
  have hk : Continuous (kernel z) := by unfold kernel; exact continuous_const.sub (continuous_const.mul (cis_cont.comp continuous_neg))
  apply Continuous.continuousOn
  unfold poisson
  exact continuous_const.div (hk.norm.pow 2) (fun s=>pow_ne_zero _ (norm_ne_zero_iff.mpr (kernel_nonzero hz s)))

theorem singular_compact {μ:Measure ℝ} [IsFiniteMeasure μ] (hs:μ anglesᶜ=0) (hn:¬ μ≪volume) (sp:SingularPoisson) :
  ∃ K:Set ℝ, IsCompact K ∧ K⊆angles ∧ 0<μ K ∧
    ∀ t∈K,Tendsto (fun n=>∫ s,poisson (w n t) s ∂μ) atTop atTop := by
  obtain ⟨B,hbad⟩ := not_forall.mp (show ¬ ∀ B:Set ℝ,volume B=0 → μ B=0 from hn)
  obtain ⟨hv,hB⟩ := _root_.not_imp.mp hbad
  let A:=toMeasurable volume B
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hvA : volume A=0 := by unfold A; rwa [measure_toMeasurable]
  have hμA : 0<μ A := (pos_iff_ne_zero.2 hB).trans_le (measure_mono (subset_toMeasurable _ _))
  let ν:=μ.restrict A
  haveI : IsFiniteMeasure ν := inferInstance
  have hle : ν≤μ := Measure.restrict_le_self
  have hνs : ν anglesᶜ=0 := le_antisymm ((hle _).trans_eq hs) (by positivity)
  have hsing : ν⟂ₘ volume := ⟨Aᶜ,hA.compl,by unfold ν; rw [Measure.restrict_apply hA.compl,compl_inter_self,measure_empty],by simpa using hvA⟩
  have hν0 : 0<ν univ := by unfold ν; rwa [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hAE := sp ν inferInstance hνs hsing
  let bad : Set ℝ := {t | ¬ Tendsto (fun n=>∫ s,poisson (w n t) s ∂ν) atTop atTop}
  have hb : ν bad=0 := ae_iff.mp hAE
  let D: Set ℝ := (toMeasurable ν bad)ᶜ
  have hD : MeasurableSet D := (measurableSet_toMeasurable _ _).compl
  have hd0 : ν Dᶜ=0 := by unfold D; rw [compl_compl,measure_toMeasurable,hb]
  have hAD : ∀ᵐ t∂ν, t∈angles∩D := by
    have H1 : ∀ᵐ t∂ν,t∈angles := ae_iff.2 hνs
    have H2 : ∀ᵐ t∂ν,t∈D := ae_iff.2 hd0
    filter_upwards [H1,H2] with t h1 h2; exact ⟨h1,h2⟩
  have hmass : ν (angles∩D)=ν univ := measure_congr (by filter_upwards [hAD] with t ht; apply propext; change t∈angles∩D ↔ t∈univ; simp [ht])
  obtain ⟨K,hK, Kc, hKp⟩ := (angles_compact.measurableSet.inter hD).exists_lt_isCompact (μ:=ν) (show (0:ℝ≥0∞)<ν (angles∩D) by rwa [hmass])
  refine ⟨K,Kc,hK.trans inter_subset_left,hKp.trans_le (hle _),?_⟩
  intro t ht
  have htD := (hK ht).2
  have htbad : t∉bad := fun hb' => htD (subset_toMeasurable _ _ hb')
  have H : Tendsto (fun n=>∫ s,poisson (w n t) s ∂ν) atTop atTop := not_not.mp htbad
  apply tendsto_atTop_mono (fun n=>?_ ) H
  exact integral_mono_measure hle (ae_of_all _ (poisson_nonneg (w_disk n t))) (poisson_integrable hs (w_disk n t))

theorem div_from_poisson {φ a:ℂ→ℂ} {μ:Measure ℝ} (hf:DiskMap φ) (h0:φ 0≠0) (h:FixData φ a)
    (sp:SchwarzPick) (rep:LogRep a μ) (t:ℝ)
    (hdiv:Tendsto (fun n=>∫ s,poisson (w n t) s ∂μ) atTop atTop) :
    Tendsto (fun n=>(boundaryF φ a (w n t)).re) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [(Filter.tendsto_atTop.1 hdiv) (2*b-1)] with n hn
  have hne : w n t≠0 := by exact mul_ne_zero (by exact_mod_cast (r_pos n).ne') (cis_ne t)
  rw [←logDeriv_eq h hf h0 sp (w_disk n t) hne,rep.2.2.2.2 (w n t) (w_disk n t) hne]
  linarith

theorem rep_ac {φ a:ℂ→ℂ} {μ:Measure ℝ} (hf:DiskMap φ) (h0:φ 0≠0) (h:FixData φ a) (rep:LogRep a μ)
    (sp:SchwarzPick) (dw:BoundaryDW) (ip:InteriorDerivativePrior) (sg:SingularPoisson) (pr:Privalov) : μ≪volume := by
  letI : IsProbabilityMeasure μ := rep.1
  letI : NullSingletonClass μ := atomless rep (by rwa [h.deriv_zero]) (fun z hz=>(h.root z hz).1)
  by_contra hn
  obtain ⟨K,hK,hKs,hKp,hdiv⟩ := singular_compact rep.2.1 hn sg
  let T:=θ μ (deriv a 0)
  have hTc : Continuous T := θ_cont _
  have hTpos : 0<volume (T '' K) := ArcTransport.positive hTc ((θ_strict _).strictMonoOn _)
    (fun u v _ huv _=>θ_inc _ huv) hK hKs hKp
  have hzeros : ∀ t∈T '' K,Angular (parabolicTest φ) (cis t) 0 := by
    rintro u ⟨t,ht,rfl⟩
    exact parabolic_of_divergence hf h0 h rep inferInstance dw ip (hKs ht) (div_from_poisson hf h0 h sp rep t (hdiv t ht))
  have H := pr (parabolicTest φ) (parabolic_analytic hf) (T '' K) (hK.image hTc) hTpos hzeros 0 zero_disk
  have H' : -φ 0=0 := by simpa [parabolicTest] using H
  exact h0 (neg_eq_zero.mp H')

end
end WAT

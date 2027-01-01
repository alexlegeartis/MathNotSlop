import Limit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open Set Finset Filter MeasureTheory Topology ENNReal
noncomputable section
namespace RS
variable {Ω S : Type*} [m : MeasurableSpace Ω] [MeasurableSpace S]
variable {μ : Measure Ω} {π : Measure S}

/-- Integrated conditional-proposal law, for integrable state/proposal observables
whose conditional absolute integrals have a uniform bound. This is the usual
conditioning identity for Y_i given the preproposal sigma-field and current X_i.
It is independent of the importance-estimator conclusion. -/
def CondKernel (μ : Measure Ω) (F : Hist Ω) (X Y : ℕ→Ω→S) (P : S→Measure S) : Prop :=
  ∀ i : ℕ, ∀ k : S×S→ℝ, Measurable k →
    (∃ L:ℝ,∀ x,Integrable (fun y=>k (x,y)) (P x) ∧
      (∫ y,|k (x,y)| ∂P x)≤L) →
    Integrable (fun w=>k (X i w,Y i w)) μ ∧
    ∀ h : RV Ω, Measurable[F.σ i] h → (∃ L:ℝ,∀ w,|h w|≤L) →
      ex μ (fun w=>h w * k (X i w,Y i w)) =
        ex μ (fun w=>h w*(∫ y,k (X i w,y) ∂P (X i w)))

structure MHData (μ : Measure Ω) (π : Measure S) (F : Hist Ω) (X Y : ℕ→Ω→S)
    (P : S→Measure S) (weight : S×S→ℝ) : Prop where
  adaptX : ∀ i, Measurable[F.σ i] (X i)
  adaptY : ∀ i, Measurable[F.σ (i+1)] (Y i)
  weight_meas : Measurable weight
  weight_nonneg : ∀ z,0≤weight z
  density : ∀ x,(P x).withDensity (fun y=>ENNReal.ofReal (weight (x,y)))=π
  proposal_law : CondKernel μ F X Y P
  lawX0 : Measure.map (X 0) μ=π
  law_pair : ∀ i, Measure.map (fun w=>(X i w,Y i w)) μ=Measure.map (fun w=>(X 0 w,Y 0 w)) μ

variable {F : Hist Ω} {X Y : ℕ→Ω→S} {P : S→Measure S} {weight : S×S→ℝ}
theorem MHData.measX (M : MHData μ π F X Y P weight) (i : ℕ) : Measurable (X i) :=
  (M.adaptX i).mono (F.le i) le_rfl
theorem MHData.measY (M : MHData μ π F X Y P weight) (i : ℕ) : Measurable (Y i) :=
  (M.adaptY i).mono (F.le _) le_rfl

theorem MHData.rowRN (M : MHData μ π F X Y P weight) {k : S→ℝ}
    (hk : Integrable k π) (x : S) :
    Integrable (fun y=>weight (x,y)*k y) (P x) ∧
      (∫ y,weight (x,y)*k y ∂P x)=(∫ y,k y ∂π) := by
  let ρ := fun y=>ENNReal.ofReal (weight (x,y))
  have hm : Measurable ρ := (M.weight_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hfin : ∀ᵐ y ∂P x,ρ y<∞ := Eventually.of_forall fun _=>ENNReal.ofReal_lt_top
  have HI := (integrable_withDensity_iff_integrable_smul' (μ:=P x) hm hfin (g:=k)).1
    ((M.density x).symm ▸ hk)
  have HE := integral_withDensity_eq_integral_toReal_smul (μ:=P x) hm hfin k
  change (∫ y,k y ∂(P x).withDensity ρ)=_ at HE
  rw [show (P x).withDensity ρ=π from M.density x] at HE
  have HR : (fun y=>(ρ y).toReal • k y)=(fun y=>weight (x,y)*k y) := by
    funext y
    simp [ρ,ENNReal.toReal_ofReal (M.weight_nonneg _),smul_eq_mul]
  rw [HR] at HI HE
  exact ⟨HI,HE.symm⟩

def rowObs (weight : S×S→ℝ) (k : S→ℝ) (z : S×S) := weight z*k z.2
def weightRV (weight : S×S→ℝ) (X Y : ℕ→Ω→S) : ℕ→RV Ω := fun i w=>weight (X i w,Y i w)
def obsRV (k : S→ℝ) (Y : ℕ→Ω→S) : ℕ→RV Ω := fun i w=>k (Y i w)

theorem MHData.sample_identity [IsProbabilityMeasure μ] (M : MHData μ π F X Y P weight)
    {k : S→ℝ} (hm : Measurable k) (hi : Integrable k π) (i : ℕ) :
    Integrable (fun w=>weightRV weight X Y i w*obsRV k Y i w) μ ∧
      CondZero μ (F.σ i) (fun w=>weightRV weight X Y i w*obsRV k Y i w-ex π k) := by
  have hM : Measurable (rowObs weight k) := M.weight_meas.mul (hm.comp measurable_snd)
  have hR : ∃ L:ℝ,∀ x,Integrable (fun y=>rowObs weight k (x,y)) (P x) ∧
      (∫ y,|rowObs weight k (x,y)| ∂P x)≤L := by
    refine ⟨ex π (fun y=>|k y|),fun x=>⟨(M.rowRN hi x).1,?_⟩⟩
    have H := (M.rowRN hi.abs x).2
    have E : (fun y=>|rowObs weight k (x,y)|)=(fun y=>weight (x,y)*|k y|) := by
      funext y
      simp only [rowObs,abs_mul,abs_of_nonneg (M.weight_nonneg (x,y))]
    rw [E]
    exact H.le
  obtain ⟨HI,HE⟩ := M.proposal_law i (rowObs weight k) hM hR
  refine ⟨HI,?_⟩
  intro h hh hb
  obtain ⟨L,hL⟩ := hb
  have hm' : Measurable h := hh.mono (F.le _) le_rfl
  have hhi : Integrable h μ := integrable_bounded hm' (Eventually.of_forall hL)
  have H := HE h hh ⟨L,hL⟩
  change ex μ (fun w=>h w*(weightRV weight X Y i w*obsRV k Y i w))=
    ex μ (fun w=>h w*(∫ y,weight (X i w,y)*k y ∂P (X i w))) at H
  simp_rw [(M.rowRN hi _).2] at H
  have E : (fun w=>(weightRV weight X Y i w*obsRV k Y i w-ex π k)*h w)=
      (fun w=>weightRV weight X Y i w*obsRV k Y i w*h w-(ex π k)*h w) := by funext w; ring
  have H' : Integrable (fun w=>weightRV weight X Y i w*obsRV k Y i w*h w) μ := integrable_test HI hm' hL
  rw [E,ex_sub H' (hhi.const_mul (ex π k)),ex_scale]
  rw [show (fun w=>weightRV weight X Y i w*obsRV k Y i w*h w)=
      (fun w=>h w*(weightRV weight X Y i w*obsRV k Y i w)) by funext w; ring,H,
    show (fun w=>h w*(∫ y,k y ∂π))=(fun w=>(ex π k)*h w) by funext w; unfold ex; ring,ex_scale,sub_self]

theorem MHData.imp_of_centered [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (M : MHData μ π F X Y P weight) {k : S→ℝ} (hm : Measurable k) (hk : ex π k=0)
    {B : ℝ} (hB : 0≤B) (hb : ∀ x,|k x|≤B) :
    ImpModel μ F (weightRV weight X Y) (obsRV k Y) (fun w=>k (X 0 w))
      (ex π (fun y=>|k y|)) B := by
  have hi : Integrable k π := integrable_bounded hm (Eventually.of_forall hb)
  have hmabs : Measurable (fun y=>|k y|) := by simpa only [Real.norm_eq_abs] using hm.norm
  let W := weightRV weight X Y
  let g := obsRV k Y
  let a := ex π (fun y=>|k y|)
  have a0 : 0≤a := ex_nonneg (Eventually.of_forall fun _=>abs_nonneg _)
  have hW (i : ℕ) := M.sample_identity (k:=fun _=>1) measurable_const (integrable_const 1) i
  have hH (i : ℕ) := M.sample_identity hm hi i
  have hV (i : ℕ) := M.sample_identity hmabs hi.abs i
  refine ⟨?_,fun i=>hm.comp (M.adaptY i),fun i w=>M.weight_nonneg _,fun i w=>hb _,hB,a0,?_,
    hm.comp (M.measX 0),fun w=>hb _,?_,?_,?_,?_,?_⟩
  · intro i
    exact M.weight_meas.comp (((M.adaptX i).mono (F.mono (Nat.le_succ i)) le_rfl).prodMk (M.adaptY i))
  · intro i; simpa only [obsRV,mul_one] using (hW i).1
  · unfold ex
    rw [←integral_map (M.measX 0).aemeasurable hmabs.aestronglyMeasurable,M.lawX0]
  · intro i
    change CondZero μ (F.σ i) (fun w=>W i w*g i w)
    simpa only [hk,sub_zero] using (hH i).2
  · exact fun i=>(hV i).2
  · intro i
    change CondZero μ (F.σ i) (fun w=>W i w-1)
    simpa only [obsRV,mul_one,ex_const] using (hW i).2
  · intro i
    let ψ := fun z:S×S=>(weight z,k z.2)
    have hψ : Measurable ψ := M.weight_meas.prodMk (hm.comp measurable_snd)
    change Measure.map (ψ ∘ fun w=>(X i w,Y i w)) μ=
      Measure.map (ψ ∘ fun w=>(X 0 w,Y 0 w)) μ
    rw [←Measure.map_map hψ ((M.measX i).prodMk (M.measY i)),
      ←Measure.map_map hψ ((M.measX 0).prodMk (M.measY 0)),M.law_pair]
end RS

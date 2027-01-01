import TieEventual
import BoundaryScore
open Set Filter Topology MeasureTheory
open scoped BigOperators ENNReal
namespace BKV
noncomputable section
lemma small_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    smallError P (fun _ _=>0) := by
  intro ε hε
  have E : (fun n : ℕ=>P {ω | ε≤|(0:ℝ)|})=(fun _=>0) := by
    funext n
    simp [not_le.mpr hε]
  rw [E]
  exact tendsto_const_nhds
lemma small_div_neg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X : ℕ→Ω→ℝ}
    (hX : smallError P X) {s : ℝ} (hs : 0<s) :
    smallError P (fun n ω=> -(X n ω)/s) := by
  intro ε hε
  have E : (fun n : ℕ=>P {ω | ε≤|-(X n ω)/s|})=
      (fun n=>P {ω | ε*s≤|X n ω|}) := by
    funext n
    congr 1; ext ω
    simp only [mem_setOf_eq,abs_div,abs_neg,abs_of_pos hs,le_div_iff₀ hs]
  rw [E]
  exact hX (ε*s) (mul_pos hε hs)
lemma av_meas {Ω : Type*} [MeasurableSpace Ω] {d : Ω→ℕ→ℝ}
    (hd : ∀ i, Measurable (fun ω=>d ω i)) {f : ℝ→ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (av d f n) := by
  unfold av
  exact (Finset.measurable_sum _ fun i _=>hf.comp (hd i)).div_const _
def sigma (g : ℝ) : ℝ := 1/(Real.sqrt 3*g^2)
lemma sigma_pos {g : ℝ} (hg : 0<g) : 0<sigma g := by unfold sigma; positivity
lemma sigma_sq {g : ℝ} (hg : 0<g) : sigma g^2=1/(3*g^4) := by
  unfold sigma
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  ring
lemma sigma_scale {g : ℝ} (hg : 0<g) (x : ℝ) :
    Real.sqrt 3*g^2*(x/sigma g)=3*g^4*x := by
  unfold sigma
  rw [div_div_eq_mul_div,div_one]
  rw [show (Real.sqrt 3*g^2)*(x*(Real.sqrt 3*g^2))=(Real.sqrt 3)^2*g^4*x by ring,
    Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
lemma avg_scoreR {Ω : Type*} (d : Ω→ℕ→ℝ) (g : ℝ) {n : ℕ} (hn : 0<n) (ω : Ω) :
    av d (scoreR g) n ω=Real.sqrt n*(2/g-mean (d ω) n) := by
  unfold av scoreR mean
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hs : (0:ℝ)<Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have he : (Real.sqrt n)^2=(n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  field_simp [hs.ne',Nat.cast_ne_zero.mpr hn.ne'] <;> rw [he] <;> ring
lemma avg_scoreH {Ω : Type*} (d : Ω→ℕ→ℝ) (g : ℝ) {n : ℕ} (hn : 0<n) (ω : Ω) :
    av d (scoreH g) n ω=Real.sqrt n*(-1/g^2+mean2 (d ω) n/6) := by
  unfold av scoreH mean2 mean
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.sum_div]
  have hs : (0:ℝ)<Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have he : (Real.sqrt n)^2=(n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  field_simp [hs.ne',Nat.cast_ne_zero.mpr hn.ne'] <;> rw [he] <;> ring
variable (μ : Measure (Sample 1)) [IsProbabilityMeasure μ]
theorem gap_limit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hμ : UnitExpLaw μ) (hM : ModelFacts μ) {g : ℝ} (hg : 0<g)
    (d : Ω→ℕ→ℝ) (hiid : IIDLaw P (obsLaw μ (trueTie g)) d 1)
    (hind : IndependentSample P (obsLaw μ (trueTie g)) d)
    (p : ℕ→Ω→Param 1) (hpmeas : ∀ n,Measurable (p n))
    (hpf : ∀ n ω,FiniteRates (p n ω))
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,globalMax μ (d ω) n (p n ω))
    (SL : BoundaryProjectionInput) (L : LimitRules) :
    weakCDF P (fun n ω=>(n:ℝ)^(1/4:ℝ)*(rates (p n ω) 1-rates (p n ω) 0))
      (Measure.map (fun z=>2*(3:ℝ)^(1/4:ℝ)*g*Real.sqrt (max 0 z)) stdNormal) := by
  let X := fun n ω=>av d (efficient g) n ω/sigma g
  let F := fun z : ℝ=>max 0 (Real.sqrt 3*g^2*z)
  let Y := fun (n : ℕ) ω=>Real.sqrt n*(toLocal (p n ω)).2
  let G := fun z : ℝ=>2*Real.sqrt z
  have hf : Measurable (efficient g) := by unfold efficient scoreH scoreR; fun_prop
  obtain ⟨hm,hv,hvint⟩ := efficient_moments μ hμ hg hM
  have HX := L.clt P (obsLaw μ (trueTie g)) d (efficient g) (sigma g) hind hiid.measurable hf
    (efficient_integrable μ hμ hg hM) hvint hm (hv.trans (sigma_sq hg).symm) (sigma_pos hg)
  have hXm : ∀ n, Measurable (X n) := fun n=> (av_meas hiid.measurable hf n).div_const _
  have hF : Continuous F := by unfold F; fun_prop
  have hG : Continuous G := by unfold G; fun_prop
  have hYm : ∀ n, Measurable (Y n) := fun n=> (measurable_snd.comp (toLocal_meas.comp (hpmeas n))).const_mul _
  have H0 : smallError P (fun n ω=>X n ω-X n ω) := by simp only [sub_self]; exact small_zero P
  have H1 := L.transfer P X X stdNormal F L.normal hXm hXm HX hF H0
  have H2 := projection_error μ P hμ hM hg d hiid hind p hpmeas hmax SL
  have HE : smallError P (fun n ω=>Y n ω-F (X n ω)) := by
    unfold Y F X
    simpa only [sigma_scale hg] using H2
  letI : IsProbabilityMeasure stdNormal := L.normal
  have Hmap := Measure.isProbabilityMeasure_map (μ:=stdNormal) hF.measurable.aemeasurable
  have H3 := L.transfer P (fun n ω=>F (X n ω)) Y (Measure.map F stdNormal) G Hmap
    (fun n=>hF.measurable.comp (hXm n)) hYm H1 hG HE
  have HE1 : (fun (n : ℕ) ω=> (n:ℝ)^(1/4:ℝ)*(rates (p n ω) 1-rates (p n ω) 0)) = (fun n ω=>G (Y n ω)) := by
    funext n ω
    rw [local_gap (hpf n ω),quarter_scale (Nat.cast_nonneg _)]
  have HE2 : (fun z=>2*(3:ℝ)^(1/4:ℝ)*g*Real.sqrt (max 0 z)) = G ∘ F := by
    funext z; exact (limit_gap hg z).symm
  rw [HE1,HE2,←Measure.map_map hG.measurable hF.measurable]
  exact H3
theorem tie_probability {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hμ : UnitExpLaw μ) (hM : ModelFacts μ) {g : ℝ} (hg : 0<g)
    (d : Ω→ℕ→ℝ) (hiid : IIDLaw P (obsLaw μ (trueTie g)) d 1)
    (hind : IndependentSample P (obsLaw μ (trueTie g)) d)
    (p : ℕ→Ω→Param 1) (hpmeas : ∀ n,Measurable (p n))
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,globalMax μ (d ω) n (p n ω))
    (L : LimitRules) :
    Tendsto (fun n=>P {ω | rates (p n ω) 1=rates (p n ω) 0}) atTop (𝓝 (ENNReal.ofReal (1/2))) := by
  let X := fun n ω=>av d (efficient g) n ω/sigma g
  let C := fun n ω=>(av d (scoreR g) n ω)^2/(4*Real.sqrt n)
  let Y := fun n ω=> (av d (efficient g) n ω-C n ω)/sigma g
  have hf : Measurable (efficient g) := by unfold efficient scoreH scoreR; fun_prop
  have hr : Measurable (scoreR g) := by unfold scoreR; fun_prop
  obtain ⟨hm,hv,hvint⟩ := efficient_moments μ hμ hg hM
  have HX := L.clt P (obsLaw μ (trueTie g)) d (efficient g) (sigma g) hind hiid.measurable hf
    (efficient_integrable μ hμ hg hM) hvint hm (hv.trans (sigma_sq hg).symm) (sigma_pos hg)
  have hXm : ∀ n,Measurable (X n) := fun n=>(av_meas hiid.measurable hf n).div_const _
  have hYm : ∀ n,Measurable (Y n) := fun n=>
    ((av_meas hiid.measurable hf n).sub (((av_meas hiid.measurable hr n).pow_const _).div_const _)).div_const _
  have Hmom := score_moments μ hμ hg hM 1 0
  simp only [one_mul,zero_mul,add_zero] at Hmom
  have HC := L.tightSquare P (obsLaw μ (trueTie g)) d (scoreR g) hind hiid.measurable hr
    Hmom.1 Hmom.2.2.1 Hmom.2.1
  have HE : smallError P (fun n ω=>Y n ω-X n ω) := by
    have H := small_div_neg P HC (sigma_pos hg)
    convert H using 1
    funext n ω; unfold X Y C; ring
  have HY := L.transfer P X Y stdNormal id L.normal hXm hYm HX continuous_id HE
  rw [Measure.map_id] at HY
  have H0 := HY 0 L.noatom
  rw [L.half] at H0
  refine L.aeEvent P (fun n=>{ω | rates (p n ω) 1=rates (p n ω) 0}) (fun n=>{ω | Y n ω≤0}) ?_ (fun n=>measurableSet_le (hYm n) measurable_const) ?_ _ H0
  · intro n
    have H : Measurable (fun ω=>rates (p n ω) 0) := by
      change Measurable (fun ω=>(p n ω).1)
      exact measurable_fst.comp (hpmeas n)
    have H' : Measurable (fun ω=>rates (p n ω) 1) := by
      change Measurable (fun ω=>((p n ω).2 0)⁻¹)
      exact ((measurable_pi_apply (0:Fin 1)).comp (measurable_snd.comp (hpmeas n))).inv
    exact measurableSet_eq_fun H' H
  · filter_upwards [eventual_ties μ P hμ hM hg d hiid,hmax] with ω ht hm
    filter_upwards [ht,hm,eventually_gt_atTop (0:ℕ)] with n H hn hnpos
    change (rates (p n ω) 1=rates (p n ω) 0) ↔ Y n ω≤0
    rw [H _ hn]
    unfold Y C
    rw [div_le_iff₀ (sigma_pos hg),zero_mul,sub_nonpos,av_efficient,avg_scoreH d g hnpos,avg_scoreR d g hnpos]
    have hs : (0:ℝ)<Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnpos)
    have HE := boundary_score_iff hg hs (mean (d ω) n) (mean2 (d ω) n)
    exact HE
end
end BKV

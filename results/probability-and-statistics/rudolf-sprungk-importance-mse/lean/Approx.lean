import Martingale
open Set Finset Filter MeasureTheory Topology
noncomputable section
namespace RS
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}

/-- Standard bounded conditional expectation theorem, with a clipped pointwise bounded representative.
Kallenberg, Foundations of Modern Probability, 2nd ed. (2002), Theorem 6.1 (i),(ii),(v). -/
def BoundedCE (μ : Measure Ω) : Prop :=
  ∀ (F : MeasurableSpace Ω) (_ : F≤m) (f : RV Ω) (L : ℝ),
    @Measurable Ω ℝ m _ f → 0≤L → (∀ w,|f w|≤L) →
    ∃ c : RV Ω, Measurable[F] c ∧ (∀ w,|c w|≤L) ∧
      @CondZero Ω m μ F (fun w=>f w-c w)

def residual (L : ℝ) (D : RV Ω) := fun w=>D w-trunc L D w
def sg (x : ℝ) : ℝ := if 0≤x then 1 else -1
theorem sg_meas : Measurable sg :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
theorem sg_abs (x : ℝ) : |sg x|=1 := by unfold sg; split <;> norm_num
theorem mul_sg (x : ℝ) : x*sg x=|x| := by
  unfold sg
  split
  · rw [mul_one,abs_of_nonneg (by assumption)]
  · rw [mul_neg_one,abs_of_neg (lt_of_not_ge (by assumption))]

theorem residual_meas {f : RV Ω} (hf : Measurable f) (L : ℝ) : Measurable (residual L f) :=
  hf.sub (trunc_meas hf L)
theorem residual_abs_bound (L : ℝ) (f : RV Ω) (w : Ω) : |residual L f w|≤|f w| := by
  unfold residual trunc
  split <;> simp
theorem residual_int {f : RV Ω} (hf : Measurable f) (hi : Integrable f μ) (L : ℝ) :
    Integrable (residual L f) μ :=
  hi.abs.mono' (residual_meas hf L).aestronglyMeasurable
    (Eventually.of_forall fun w=>by simpa only [Real.norm_eq_abs] using residual_abs_bound L f w)
theorem residual_sqInt [IsFiniteMeasure μ] {f : RV Ω} (hf : SqInt μ f) {L : ℝ} (hL : 0≤L) :
    SqInt μ (residual L f) := sqInt_sub hf (sqInt_bounded (trunc_meas hf.1 L) hL (Eventually.of_forall (trunc_bound hL f)))

theorem tail_L1 {f : RV Ω} (hf : Measurable f) (hi : Integrable f μ) :
    Tendsto (fun n : ℕ=>ex μ (fun w=>|residual n f w|)) atTop (𝓝 0) := by
  have H := tendsto_integral_of_dominated_convergence
    (μ:=μ) (F:=fun n w=>|residual n f w|) (f:=fun _=>0)
    (fun w=>|f w|)
    (fun n=>by simpa only [Real.norm_eq_abs] using (residual_meas hf n).norm.aestronglyMeasurable)
    hi.abs
    (fun n=>Eventually.of_forall (fun w=>by rw [Real.norm_eq_abs,abs_abs]; exact residual_abs_bound n f w))
    (Eventually.of_forall (fun w=>by
      apply tendsto_const_nhds.congr'
      filter_upwards [trunc_eventual f w] with n hn
      simp [residual,hn]))
  simpa only [ex,integral_zero] using H

theorem tail_L2 {f : RV Ω} (hf : SqInt μ f) :
    Tendsto (fun n : ℕ=>sqMom μ (residual n f)) atTop (𝓝 0) := by
  have H := tendsto_integral_of_dominated_convergence
    (μ:=μ) (F:=fun n w=>(residual n f w)^2) (f:=fun _=>0)
    (fun w=>f w^2)
    (fun n=>((residual_meas hf.1 n).pow_const 2).aestronglyMeasurable)
    hf.2
    (fun n=>Eventually.of_forall (fun w=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs (residual n f w),←sq_abs (f w)]
      exact pow_le_pow_left₀ (abs_nonneg _) (residual_abs_bound n f w) 2))
    (Eventually.of_forall (fun w=>by
      apply tendsto_const_nhds.congr'
      filter_upwards [trunc_eventual f w] with n hn
      simp [residual,hn]))
  simpa only [sqMom,ex,integral_zero] using H

def SameLaw (μ : Measure Ω) (D : ℕ→RV Ω) : Prop :=
  ∀ i,Measure.map (D i) μ=Measure.map (D 0) μ

theorem law_ex {D : ℕ→RV Ω} (hD : ∀ i,Measurable (D i)) (h : SameLaw μ D)
    {φ : ℝ→ℝ} (hφ : Measurable φ) (i : ℕ) :
    ex μ (fun w=>φ (D i w))=ex μ (fun w=>φ (D 0 w)) := by
  unfold ex
  rw [←integral_map (hD i).aemeasurable hφ.aestronglyMeasurable,h i,
    integral_map (hD 0).aemeasurable hφ.aestronglyMeasurable]

theorem law_sqMom {D : ℕ→RV Ω} (hD : ∀ i,Measurable (D i)) (h : SameLaw μ D)
    (i : ℕ) : sqMom μ (D i)=sqMom μ (D 0) :=
  law_ex hD h (measurable_id.pow_const 2) i

theorem law_tail1 {D : ℕ→RV Ω} (hD : ∀ i,Measurable (D i)) (h : SameLaw μ D) (L : ℝ) (i : ℕ) :
    ex μ (fun w=>|residual L (D i) w|)=ex μ (fun w=>|residual L (D 0) w|) := by
  have hm : Measurable (fun x:ℝ=>|residual L id x|) := by
    simpa only [Real.norm_eq_abs] using (residual_meas measurable_id L).norm
  exact law_ex hD h hm i

theorem law_tail2 {D : ℕ→RV Ω} (hD : ∀ i,Measurable (D i)) (h : SameLaw μ D) (L : ℝ) (i : ℕ) :
    sqMom μ (residual L (D i))=sqMom μ (residual L (D 0)) :=
  law_ex hD h ((residual_meas measurable_id L).pow_const 2) i

structure CenteredTrunc (μ : Measure Ω) (H : Hist Ω) (D : ℕ→RV Ω) (L : ℝ) where
  c : ℕ→RV Ω
  meas : ∀ i,Measurable[H.σ i] (c i)
  bound : ∀ i w,|c i w|≤L
  zero : ∀ i,CondZero μ (H.σ i) (fun w=>trunc L (D i) w-c i w)

theorem centeredTrunc_exists (hCE : BoundedCE μ) {H : Hist Ω} {D : ℕ→RV Ω}
    (hD : MDS μ H D) {L : ℝ} (hL : 0≤L) : Nonempty (CenteredTrunc μ H D L) := by
  have H' (i : ℕ) := hCE (H.σ i) (H.le i) (trunc L (D i)) L
    (trunc_meas (hD.meas i) L) hL (trunc_bound hL (D i))
  choose c hm hb hz using H'
  exact ⟨⟨c,hm,hb,hz⟩⟩

def CenteredTrunc.A {H : Hist Ω} {D : ℕ→RV Ω} {L : ℝ} (T : CenteredTrunc μ H D L) : ℕ→RV Ω :=
  fun i w=>trunc L (D i) w-T.c i w

theorem CenteredTrunc.A_bound {H : Hist Ω} {D : ℕ→RV Ω} {L : ℝ}
    (T : CenteredTrunc μ H D L) (hL : 0≤L) (i : ℕ) (w : Ω) : |T.A i w|≤2*L := by
  exact (abs_sub _ _).trans (by linarith [trunc_bound hL (D i) w,T.bound i w])
theorem CenteredTrunc.A_mds [IsFiniteMeasure μ] {H : Hist Ω} {D : ℕ→RV Ω} {L : ℝ}
    (T : CenteredTrunc μ H D L) (hD : MDS μ H D) (hL : 0≤L) : MDS μ H T.A := by
  have hm (i : ℕ) : Measurable[H.σ (i+1)] (T.A i) :=
    (trunc_meas (hD.adapt i) L).sub ((T.meas i).mono (H.mono (Nat.le_succ i)) le_rfl)
  exact ⟨hm,fun i=>integrable_bounded ((hm i).mono (H.le _) le_rfl)
    (Eventually.of_forall (T.A_bound hL i)),T.zero⟩

theorem CenteredTrunc.error_eq {H : Hist Ω} {D : ℕ→RV Ω} {L : ℝ}
    (T : CenteredTrunc μ H D L) (i : ℕ) (w : Ω) :
    D i w-T.A i w=residual L (D i) w+T.c i w := by unfold CenteredTrunc.A residual; ring

theorem CenteredTrunc.error_L2 [IsFiniteMeasure μ] {H : Hist Ω} {D : ℕ→RV Ω} {L : ℝ}
    (T : CenteredTrunc μ H D L) (hD : MDS μ H D) (hL : 0≤L) (hSq : ∀ i,SqInt μ (D i))
    (i : ℕ) : sqMom μ (fun w=>D i w-T.A i w)≤sqMom μ (residual L (D i)) := by
  have hA := T.A_mds hD hL
  have hE := hD.sub hA
  have hc : SqInt μ (T.c i) := sqInt_bounded ((T.meas i).mono (H.le _) le_rfl) hL (Eventually.of_forall (T.bound i))
  have hs : SqInt μ (fun w=>D i w-T.A i w) := sqInt_sub (hSq i)
    (sqInt_bounded (hA.meas i) (by positivity) (Eventually.of_forall (T.A_bound hL i)))
  have hz := hE.zero i (T.c i) (T.meas i) ⟨L,T.bound i⟩
  have HH : residual L (D i)=(fun w=>(D i w-T.A i w)+(-1)*T.c i w) := by
    funext w; rw [T.error_eq]; ring
  rw [HH,sqMom_add hs (sqInt_scale (-1) hc),sqMom_scale]
  have ez : ex μ (fun w=>(D i w-T.A i w)*(-1*T.c i w))=0 := by
    rw [show (fun w=>(D i w-T.A i w)*(-1*T.c i w))=(fun w=>-1*((D i w-T.A i w)*T.c i w)) by funext w; ring,ex_scale,hz,mul_zero]
  rw [ez,mul_zero,add_zero]
  nlinarith [sqMom_nonneg μ (T.c i)]

theorem CenteredTrunc.error_L1 [IsFiniteMeasure μ] {H : Hist Ω} {D : ℕ→RV Ω} {L : ℝ}
    (T : CenteredTrunc μ H D L) (hD : MDS μ H D) (hL : 0≤L)
    (i : ℕ) : ex μ (fun w=>|D i w-T.A i w|)≤2*ex μ (fun w=>|residual L (D i) w|) := by
  let c := T.c i
  let r := residual L (D i)
  let g := fun w=>sg (c w)
  have hc : Measurable c := (T.meas i).mono (H.le _) le_rfl
  have hci : Integrable c μ := integrable_bounded hc (Eventually.of_forall (T.bound i))
  have hri : Integrable r μ := residual_int (hD.meas i) (hD.int i) L
  have hg : Measurable[H.σ i] g := sg_meas.comp (T.meas i)
  have hgb : ∀ w,|g w|≤1 := fun w=>le_of_eq (sg_abs _)
  have hg' := hg.mono (H.le i) le_rfl
  have hrg := integrable_test hri hg' hgb
  have hcg := integrable_test hci hg' hgb
  have hz := (hD.sub (T.A_mds hD hL)).zero i g hg ⟨1,hgb⟩
  have hEq : (fun w=>(D i w-T.A i w)*g w)=(fun w=>r w*g w+c w*g w) := by
    funext w; rw [T.error_eq]; change (r w+c w)*g w=_; ring
  rw [hEq,ex_add hrg hcg,show (fun w=>c w*g w)=(fun w=>|c w|) by funext w; exact mul_sg _] at hz
  have hbr : |ex μ (fun w=>r w*g w)|≤ex μ (fun w=>|r w|) := by
    have H := abs_integral_le_integral_abs (μ:=μ) (f:=fun w=>r w*g w)
    simpa only [ex,abs_mul,show ∀ w,|g w|=1 from fun w=>sg_abs _,mul_one] using H
  have hc0 : ex μ (fun w=>|c w|)≤ex μ (fun w=>|r w|) := by
    have H := neg_abs_le (ex μ (fun w=>r w*g w))
    linarith
  have hEi := ((hD.sub (T.A_mds hD hL)).int i).abs
  have H := ex_mono hEi (hri.abs.add hci.abs)
    (Eventually.of_forall fun w=>by rw [T.error_eq]; exact abs_add_le _ _)
  change ex μ (fun w=>|D i w-T.A i w|)≤ex μ (fun w=>|r w|+|c w|) at H
  rw [ex_add hri.abs hci.abs] at H
  linarith

end RS

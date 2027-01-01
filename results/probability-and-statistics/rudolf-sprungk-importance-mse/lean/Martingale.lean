import Prob
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Set Finset Filter MeasureTheory Topology
noncomputable section
namespace RS
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}

structure Hist (Ω : Type*) [m : MeasurableSpace Ω] where
  σ : ℕ→MeasurableSpace Ω
  mono : Monotone σ
  le : ∀ i,σ i≤m

def CondZero (μ : Measure Ω) (F : MeasurableSpace Ω) (d : RV Ω) : Prop :=
  ∀ h : RV Ω, Measurable[F] h → (∃ L : ℝ,∀ w,|h w|≤L) →
    @ex Ω m μ (fun w=>d w*h w)=0

structure MDS (μ : Measure Ω) (H : Hist Ω) (D : ℕ→RV Ω) : Prop where
  adapt : ∀ i,Measurable[H.σ (i+1)] (D i)
  int : ∀ i,Integrable (D i) μ
  zero : ∀ i,CondZero μ (H.σ i) (D i)

theorem MDS.meas {H : Hist Ω} {D : ℕ→RV Ω} (hD : MDS μ H D) (i : ℕ) :
    Measurable (D i) := (hD.adapt i).mono (H.le _) le_rfl

theorem MDS.sum_past {H : Hist Ω} {D : ℕ→RV Ω} (hD : MDS μ H D) (n : ℕ) :
    Measurable[H.σ n] (sumRV n D) := by
  change Measurable[H.σ n] (fun w=>∑ i∈range n,D i w)
  exact Finset.measurable_sum _ fun i hi=>(hD.adapt i).mono (H.mono (Nat.succ_le_of_lt (mem_range.mp hi))) le_rfl

theorem integrable_test {d h : RV Ω} (hd : Integrable d μ) (hh : Measurable h)
    {L : ℝ} (hL : ∀ w,|h w|≤L) : Integrable (fun w=>d w*h w) μ := by
  apply (hd.abs.mul_const L).mono' (hd.aestronglyMeasurable.mul hh.aestronglyMeasurable)
  filter_upwards with w
  change |d w*h w|≤|d w| * L
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hL w) (abs_nonneg _)

theorem MDS.sub {H : Hist Ω} {D E : ℕ→RV Ω} (hD : MDS μ H D) (hE : MDS μ H E) :
    MDS μ H (fun i w=>D i w-E i w) := by
  refine ⟨fun i=>(hD.adapt i).sub (hE.adapt i),fun i=>(hD.int i).sub (hE.int i),?_⟩
  intro i h hm hb
  obtain ⟨L,hL⟩ := hb
  have hh : Measurable h := hm.mono (H.le _) le_rfl
  have hd := integrable_test (hD.int i) hh hL
  have he := integrable_test (hE.int i) hh hL
  rw [show (fun w=>(D i w-E i w)*h w)=(fun w=>D i w*h w-E i w*h w) by funext w; ring,
    ex_sub hd he,hD.zero i h hm ⟨L,hL⟩,hE.zero i h hm ⟨L,hL⟩,sub_self]

def trunc (L : ℝ) (f : RV Ω) : RV Ω := fun w=>if |f w|≤L then f w else 0
theorem trunc_meas {s : MeasurableSpace Ω} {f : RV Ω} (hf : Measurable[s] f) (L : ℝ) :
    Measurable[s] (trunc L f) := by
  classical
  have h : MeasurableSet[s] {w | |f w|≤L} := by
    simpa only [Real.norm_eq_abs] using (measurableSet_le hf.norm measurable_const : MeasurableSet[s] {w | ‖f w‖≤L})
  exact Measurable.ite h hf measurable_const
theorem trunc_bound {L : ℝ} (hL : 0≤L) (f : RV Ω) (w : Ω) : |trunc L f w|≤L := by
  unfold trunc
  split
  · assumption
  · simpa using hL
theorem trunc_le_abs (L : ℝ) (f : RV Ω) (w : Ω) : |trunc L f w|≤|f w| := by
  unfold trunc
  split <;> simp
theorem trunc_eventual (f : RV Ω) (w : Ω) :
    ∀ᶠ n : ℕ in atTop,trunc n f w=f w := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (|f w|))] with n hn
  simp [trunc,hn]

/-- Extend bounded predictable tests to any integrable product by dominated convergence. -/
abbrev Intg (μ : Measure Ω) (f : RV Ω) := Integrable f μ
theorem condZero_ext {F : MeasurableSpace Ω} (hF : F≤m) {d h : RV Ω}
    (hd : @Measurable Ω ℝ m _ d) (hh : @Measurable Ω ℝ F _ h) (hzero : @CondZero Ω m μ F d)
    (hi : @Intg Ω m μ (fun w=>d w*h w)) : @ex Ω m μ (fun w=>d w*h w)=0 := by
  letI : MeasurableSpace Ω := m
  have H := tendsto_integral_of_dominated_convergence
    (μ:=μ) (F:=fun n w=>d w*trunc n h w) (f:=fun w=>d w*h w)
    (fun w=>|d w*h w|)
    (fun n=>(hd.mul ((trunc_meas hh n).mono hF le_rfl)).aestronglyMeasurable)
    hi.abs
    (fun n=>Eventually.of_forall (fun w=>by rw [Real.norm_eq_abs,abs_mul,abs_mul]; exact mul_le_mul_of_nonneg_left (trunc_le_abs n h w) (abs_nonneg _)))
    (Eventually.of_forall (fun w=>by
      apply tendsto_const_nhds.congr'
      filter_upwards [trunc_eventual h w] with n hn
      simp [hn]))
  have h0 (n : ℕ) : (∫ w,d w*trunc n h w ∂μ)=0 :=
    hzero (trunc n h) (trunc_meas hh n) ⟨n,trunc_bound (by positivity) h⟩
  simp_rw [h0] at H
  exact tendsto_nhds_unique H tendsto_const_nhds

theorem MDS.mean_zero {H : Hist Ω} {D : ℕ→RV Ω} (hD : MDS μ H D) (i : ℕ) :
    ex μ (D i)=0 := by
  simpa only [mul_one] using hD.zero i (fun _=>1) measurable_const ⟨1,by simp⟩

theorem cross_sum_zero [IsFiniteMeasure μ] {H : Hist Ω} {D : ℕ→RV Ω}
    (hD : MDS μ H D) (hSq : ∀ i,SqInt μ (D i)) (n : ℕ) :
    ex μ (fun w=>sumRV n D w*D n w)=0 := by
  have H' := condZero_ext (H.le n) (hD.meas n) (hD.sum_past n) (hD.zero n)
    (sqInt_prod (hSq n) (sumRV_sqInt hSq n))
  simpa only [mul_comm] using H'

theorem square_sum [IsFiniteMeasure μ] {H : Hist Ω} {D : ℕ→RV Ω}
    (hD : MDS μ H D) (hSq : ∀ i,SqInt μ (D i)) (n : ℕ) :
    sqMom μ (sumRV n D)=∑ i∈range n,sqMom μ (D i) := by
  induction n with
  | zero => simp [sqMom,ex,sumRV,sumN]
  | succ n ih =>
    rw [sumRV_succ,sqMom_add (sumRV_sqInt hSq n) (hSq n),cross_sum_zero hD hSq n,ih,sum_range_succ,mul_zero,add_zero]
theorem square_scaled [IsFiniteMeasure μ] {H : Hist Ω} {D : ℕ→RV Ω}
    (hD : MDS μ H D) (hSq : ∀ i,SqInt μ (D i)) {n : ℕ} (hn : 0<n) :
    sqMom μ (scRV n D)=(∑ i∈range n,sqMom μ (D i))/n := by
  rw [scRV_eq,sqMom_scale,square_sum hD hSq,inv_pow,Real.sq_sqrt (by positivity),div_eq_mul_inv,mul_comm]

theorem square_avg [IsFiniteMeasure μ] {H : Hist Ω} {D : ℕ→RV Ω}
    (hD : MDS μ H D) (hSq : ∀ i,SqInt μ (D i)) (n : ℕ) :
    sqMom μ (avgRV n D)=(∑ i∈range n,sqMom μ (D i))/(n:ℝ)^2 := by
  rw [avgRV_eq,sqMom_scale,square_sum hD hSq,inv_pow,div_eq_mul_inv,mul_comm]

theorem bounded_mom [IsProbabilityMeasure μ] {f : RV Ω} {L : ℝ}
    (hm : Measurable f) (hL0 : 0≤L) (hL : ∀ᵐ w ∂μ,|f w|≤L) : sqMom μ f≤L^2 := by
  have H := ex_mono (sqInt_bounded hm hL0 hL).2 (integrable_const (L^2))
    (hL.mono fun w hw=>by rw [←sq_abs (f w)]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2)
  simpa only [sqMom,ex_const] using H

theorem sum_abs_bound {D : ℕ→RV Ω} {L : ℝ} (hL : ∀ i w,|D i w|≤L)
    (n : ℕ) (w : Ω) : |sumRV n D w|≤n*L := by
  unfold sumRV sumN
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s:=range n) (fun i _=>hL i w)

theorem fourth_step_scalar (s d L : ℝ) (hL : 0≤L) (hd : |d|≤L) :
    (s+d)^4≤s^4+4*(s^3*d)+8*L^2*s^2+3*L^4 := by
  have h₂ : d^2≤L^2 := by rw [←sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have h₄ : d^4≤L^4 := by nlinarith [pow_le_pow_left₀ (sq_nonneg d) h₂ 2]
  nlinarith [sq_nonneg (s*d-d^2),mul_le_mul_of_nonneg_right h₂ (sq_nonneg s)]

def fourthMom (μ : Measure Ω) (f : RV Ω) := ex μ (fun w=>f w^4)
theorem bounded_pow_int [IsFiniteMeasure μ] {f : RV Ω} {L : ℝ} (hL0 : 0≤L)
    (hM : Measurable f) (hL : ∀ w,|f w|≤L) (k : ℕ) :
    Integrable (fun w=>f w^k) μ :=
  integrable_bounded (B:=L^k) (hM.pow_const k)
    (Eventually.of_forall fun w=>by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hL w) k)

theorem fourth_sum [IsProbabilityMeasure μ] {H : Hist Ω} {D : ℕ→RV Ω}
    (hD : MDS μ H D) {L : ℝ} (hL0 : 0≤L) (hL : ∀ i w,|D i w|≤L) (n : ℕ) :
    fourthMom μ (sumRV n D)≤4*(n:ℝ)^2*L^4 := by
  have hSq (i : ℕ) : SqInt μ (D i) := sqInt_bounded (μ:=μ) (hD.meas i) hL0 (Eventually.of_forall (hL i))
  have hMom (i : ℕ) := bounded_mom (μ:=μ) (hD.meas i) hL0 (Eventually.of_forall (hL i))
  have hSum (n : ℕ) : sqMom μ (sumRV n D)≤n*L^2 := by
    rw [square_sum hD hSq]
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (s:=range n) (fun i _=>hMom i)
  induction n with
  | zero => simp [fourthMom,ex,sumRV,sumN]
  | succ n ih =>
    let S := sumRV n D
    have hm : Measurable S := sumRV_meas hD.meas n
    have hb (w : Ω) : |S w|≤n*L := sum_abs_bound hL n w
    have hp := bounded_pow_int (μ:=μ) (by positivity : 0≤(n:ℝ)*L) hm hb 4
    have h3 := integrable_test (hD.int n) (hm.pow_const 3)
      (L:=(n*L)^3) (fun w=>by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb w) 3)
    have hz : ex μ (fun w=>S w^3*D n w)=0 := by
      have H' := hD.zero n (fun w=>S w^3) ((hD.sum_past n).pow_const 3)
        ⟨(n*L)^3,fun w=>by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb w) 3⟩
      simpa only [mul_comm] using H'
    have h3' : Integrable (fun w=>S w^3*D n w) μ := by simpa only [mul_comm] using h3
    have h2 := (sumRV_sqInt hSq n).2
    have hnext := bounded_pow_int (μ:=μ) (by positivity : 0≤((n+1:ℕ):ℝ)*L)
      (sumRV_meas hD.meas (n+1)) (sum_abs_bound hL (n+1)) 4
    have H' := ex_mono hnext (((hp.add (h3'.const_mul 4)).add
        (h2.const_mul (8*L^2))).add (integrable_const (3*L^4)))
      (Eventually.of_forall fun w=>by rw [sumRV_succ]; exact fourth_step_scalar _ _ _ hL0 (hL n w))
    change fourthMom μ (sumRV (n+1) D)≤ex μ (fun w=>S w^4+4*(S w^3*D n w)+8*L^2*S w^2+3*L^4) at H'
    rw [ex_add (f:=fun w=>S w^4+4*(S w^3*D n w)+8*L^2*S w^2)
      ((hp.add (h3'.const_mul 4)).add (h2.const_mul (8*L^2))) (integrable_const (3*L^4)),ex_const,
      ex_add (f:=fun w=>S w^4+4*(S w^3*D n w)) (hp.add (h3'.const_mul 4)) (h2.const_mul (8*L^2)),
      ex_add (f:=fun w=>S w^4) hp (h3'.const_mul 4),ex_scale,ex_scale,hz,mul_zero,add_zero] at H'
    change fourthMom μ (sumRV (n+1) D)≤fourthMom μ S+8*L^2*sqMom μ S+3*L^4 at H'
    have H2 := mul_le_mul_of_nonneg_left (hSum n) (show 0≤8*L^2 by positivity)
    push_cast
    nlinarith [ih,H2,show 0≤L^4 by positivity]

theorem fourth_scaled [IsProbabilityMeasure μ] {H : Hist Ω} {D : ℕ→RV Ω}
    (hD : MDS μ H D) {L : ℝ} (hL0 : 0≤L) (hL : ∀ i w,|D i w|≤L) {n : ℕ} (hn : 0<n) :
    fourthMom μ (scRV n D)≤4*L^4 := by
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have he : (Real.sqrt (n:ℝ))^4=(n:ℝ)^2 := by rw [show (Real.sqrt (n:ℝ))^4=((Real.sqrt (n:ℝ))^2)^2 by ring,Real.sq_sqrt (by positivity)]
  rw [scRV_eq,fourthMom]
  simp only [mul_pow,ex_scale,inv_pow,he]
  rw [←div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity : 0<(n:ℝ)^2)).2
  change fourthMom μ (sumRV n D)≤4*L^4*(n:ℝ)^2
  nlinarith [fourth_sum (μ:=μ) hD hL0 hL n]

end RS

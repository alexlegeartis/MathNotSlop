import Empirical
import Dirichlet
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
open Set Filter Function Finset MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology BigOperators
namespace PB
noncomputable section

theorem weight_term (x : ℕ→Ray) (s t : ℝ) (n : ℕ) :
    (weight x s (enumeration x n))^t=AbelBridge.zterm (t/s) n := by
  unfold weight AbelBridge.zterm AbelBridge.N
  rw [rank_enum,←Real.rpow_mul (by positivity),show -(1/s)*t=-(t/s) by ring]
  push_cast; rfl

theorem weight_abscissa (x : ℕ→Ray) {s : ℝ} (hs : 0<s) (t : ℝ) :
    Summable (fun v : Vertex=>(weight x s v)^t) ↔ s<t := by
  have he : Summable (fun v : Vertex=>(weight x s v)^t) ↔
      Summable (fun n : ℕ=>(weight x s (enumeration x n))^t) :=
    ((enumeration x).summable_iff).symm
  rw [he]
  simp_rw [weight_term]
  have hterm : Summable (AbelBridge.zterm (t/s)) ↔ -(t/s)< -1 := by
    unfold AbelBridge.zterm AbelBridge.N
    rw [show (fun n : ℕ=>((n:ℝ)+1)^(-(t/s)))=(fun n : ℕ=>((n+1:ℕ):ℝ)^(-(t/s))) by funext n; push_cast; rfl]
    exact (summable_nat_add_iff (f:=fun n : ℕ=>(n:ℝ)^(-(t/s))) 1).trans Real.summable_nat_rpow
  rw [hterm]
  constructor <;> intro h
  · have hh : 1<t/s := by linarith
    have hu := (lt_div_iff₀ hs).mp hh
    simpa using hu
  · have hh : 1<t/s := (lt_div_iff₀ hs).mpr (by simpa using h)
    linarith

def spectralZeta (x : ℕ→Ray) (s t : ℝ) : ℝ := 2*(∑' v : Vertex,(weight x s v)^t)
theorem spectralZeta_eq (x : ℕ→Ray) (s t : ℝ) :
    spectralZeta x s t=2*AbelBridge.zeta (t/s) := by
  unfold spectralZeta AbelBridge.zeta
  congr 1
  rw [←(enumeration x).tsum_eq]
  exact tsum_congr fun n=>weight_term x s t n

-- Complex Dirichlet series, using exp(z log r) for positive real weights.
def zetaComplexSeries (q : ℂ) : ℂ := ∑' n : ℕ,Complex.exp (-q*(Real.log ((n:ℝ)+1):ℂ))
def spectralZetaComplex (x : ℕ→Ray) (s : ℝ) (z : ℂ) : ℂ :=
    2*(∑' v : Vertex,Complex.exp (z*(Real.log (weight x s v):ℂ)))
theorem spectralZetaComplex_eq (x : ℕ→Ray) (s : ℝ) (z : ℂ) :
    spectralZetaComplex x s z=2*zetaComplexSeries (z/(s:ℂ)) := by
  unfold spectralZetaComplex zetaComplexSeries
  congr 1
  rw [←(enumeration x).tsum_eq]
  apply tsum_congr
  intro n
  congr 1
  unfold weight
  rw [rank_enum,Real.log_rpow (by positivity)]
  push_cast
  ring

def trace (x : ℕ→Ray) (s t : ℝ) (τ : Choice x s) (f : Ray→ℝ) : ℝ :=
    ∑' v : Vertex,(f (τ.plus v)+f (τ.minus v))*(weight x s v)^t
theorem trace_eq (x : ℕ→Ray) (s t : ℝ) (τ : Choice x s) (f : Ray→ℝ) :
    trace x s t τ f=2*(∑' n,endpointObs τ f n*AbelBridge.zterm (t/s) n) := by
  unfold trace
  rw [←(enumeration x).tsum_eq,←tsum_mul_left]
  apply tsum_congr; intro n
  rw [weight_term]
  unfold endpointObs
  ring
theorem normalized_trace_eq (x : ℕ→Ray) {s t : ℝ} (hs : 0<s) (ht : s<t)
    (τ : Choice x s) (f : Ray→ℝ) :
    trace x s t τ f/spectralZeta x s t=
      (∑' n,endpointObs τ f n*AbelBridge.zterm (t/s) n)/AbelBridge.zeta (t/s) := by
  rw [trace_eq,spectralZeta_eq]
  have h : 0<AbelBridge.zeta (t/s) := AbelBridge.zeta_pos ((lt_div_iff₀ hs).mpr (by simpa using ht))
  field_simp [h.ne']
  <;> ring

theorem tendsto_scaled_right {s : ℝ} (hs : 0<s) : Tendsto (fun t : ℝ=>t/s) (𝓝[>]s) (𝓝[>]1) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht : Tendsto (fun t : ℝ=>t/s) (𝓝 s) (𝓝 (s/s)) :=
      (continuous_id.div_const s).continuousAt.tendsto
    rw [div_self hs.ne'] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (lt_div_iff₀ hs).mpr (by simpa using ht)

theorem normalized_trace_limit {ν : Measure Ray} {x : ℕ→Ray} {s : ℝ} (hs : 0<s)
    (hx : GenericSequence ν x) (τ : Choice x s) (f : Ray→ℝ) (hf : Continuous f) :
    Tendsto (fun t=>trace x s t τ f/spectralZeta x s t) (𝓝[>]s) (𝓝 (∫ y,f y ∂ν)) := by
  obtain ⟨M,_,hM⟩:=continuous_abs_bounded f hf
  have h := AbelBridge.dirichlet_abel (endpointObs τ f) M (∫ y,f y ∂ν)
      (endpoint_bound τ f hM) (endpoint_average_limit hs hx τ f hf)
  apply (h.comp (tendsto_scaled_right hs)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (normalized_trace_eq x hs ht τ f).symm

-- Known classical simple pole, residue one, stated for the real Dirichlet
-- sum. Independently published, e.g. DLMF §25.2 and Mathlib RiemannZeta's
-- theorem tendsto_sub_mul_tsum_nat_rpow (module not in shared cache).
def RiemannResidueInput : Prop :=
  Tendsto (fun q : ℝ=>(q-1)*AbelBridge.zeta q) (𝓝[>]1) (𝓝 1)

theorem spectral_residue (prior : RiemannResidueInput) (x : ℕ→Ray) {s : ℝ} (hs : 0<s) :
    Tendsto (fun t=>(t-s)*spectralZeta x s t) (𝓝[>]s) (𝓝 (2*s)) := by
  have h := prior.comp (tendsto_scaled_right hs)
  have hh := h.const_mul (2*s)
  rw [mul_one] at hh
  apply hh.congr'
  exact Eventually.of_forall fun t=>by
    simp only [Function.comp_apply,spectralZeta_eq]
    field_simp [hs.ne']
    <;> ring

theorem residue_trace (prior : RiemannResidueInput) {ν : Measure Ray} {x : ℕ→Ray} {s : ℝ}
    (hs : 0<s) (hx : GenericSequence ν x) (τ : Choice x s) (f : Ray→ℝ) (hf : Continuous f) :
    Tendsto (fun t=>(t-s)*trace x s t τ f) (𝓝[>]s) (𝓝 ((2*s)*(∫ y,f y ∂ν))) := by
  apply ((spectral_residue prior x hs).mul (normalized_trace_limit hs hx τ f hf)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change s<t at ht
  have hz : spectralZeta x s t≠0 := by
    rw [spectralZeta_eq]
    exact mul_ne_zero (by norm_num) (AbelBridge.zeta_pos ((lt_div_iff₀ hs).mpr (by simpa using ht))).ne'
  field_simp [hz]
  <;> ring

-- Covering numbers by genuine finite families of metric balls and the usual
-- upper box exponent (closed or open balls give the same asymptotic exponent).
def coverCount (d : MetricSpace Ray) (r : ℝ) : ℕ :=
  letI := d
  sInf {n : ℕ | ∃ F : Finset Ray,F.card=n ∧ ∀ y,∃ z∈F,dist y z≤r}
def upperBoxDim (d : MetricSpace Ray) : ℝ≥0∞ :=
  limsup (fun ρ : ℝ=>ENNReal.ofReal (Real.log (coverCount d ρ)/(Real.log (1/ρ)))) (𝓝[>]0)

-- Exact bounded-binary-branching special case of Pearson–Bellissard, Thm 2.
-- The weighted binary boundary is genuine: the metric and all cylinder
-- diameters are given, compactness and weights down every path checked.
def BinaryBoxTheoremInput : Prop :=
  ∀ (d : MetricSpace Ray) (w : Vertex→ℝ) (s : ℝ),
    letI := d
    IsCompact (Set.univ : Set Ray) →
    (∀ v,0<w v) →
    (∀ v b,w (child v b)<w v) →
    (∀ y : Ray,Tendsto (fun n=>w (vnode y n)) atTop (𝓝 0)) →
    (∀ y z : Ray,y≠z→dist y z=w (vnode y (PiNat.firstDiff y z))) →
    (∀ v,Metric.ediam (Cylinder v.val)=ENNReal.ofReal (w v)) →
    (∀ t : ℝ,Summable (fun v=>(w v)^t) ↔ s<t) →
    upperBoxDim d=ENNReal.ofReal s

theorem upper_box_eq (prior : BinaryBoxTheoremInput) (x : ℕ→Ray) {s : ℝ} (hs : 0<s) :
    upperBoxDim (rankMetric x hs)=ENNReal.ofReal s := by
  letI := rankMetric x hs
  exact prior (rankMetric x hs) (weight x s) s isCompact_univ (weight_pos x s)
    (fun v b=>weight_lt_of_rank_lt x hs (rank_child_lt x v b))
    (weight_node_tendsto_zero x hs) (fun _ _ h=>δ_ne x s h)
    (cylinder_diameter x hs) (weight_abscissa x hs)

#print axioms weight_abscissa
#print axioms spectralZetaComplex_eq
#print axioms normalized_trace_limit
#print axioms residue_trace
#print axioms upper_box_eq
end
end PB

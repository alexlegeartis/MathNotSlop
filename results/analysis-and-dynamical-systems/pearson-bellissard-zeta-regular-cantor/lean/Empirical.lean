import Sparse
import RankHausdorff
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
open Set Filter Function Finset MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology BigOperators
namespace PB
noncomputable section

def average (a : ℕ→ℝ) (n : ℕ) : ℝ := (∑ i∈range n,a i)/(n:ℝ)

/-- Bounded observations with errors tending to zero off the sparse repair
    indices have the same Cesaro mean. -/
theorem approx_sparse_diff (a b : ℕ→ℝ) (M : ℝ) (hM : 0≤M)
    (hbd : ∀ i,|a i-b i|≤M)
    (hgood : ∀ ε>0,∃ N,∀ i≥N,¬Force i→|a i-b i|≤ε) :
    Tendsto (fun n=>average a n-average b n) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩:=hgood (ε/2) (by positivity)
  let c : ℕ→ℝ := fun i=>if i<N ∨ Force i then 1 else 0
  have hc : Tendsto (average c) atTop (𝓝 0) := by
    have hh := sparse_diff c (fun _=>0) N (by intro i; unfold c; split_ifs <;> norm_num)
      (by intro i hi hF; simp [c,not_lt_of_ge hi,hF])
    change Tendsto (fun n => (∑ i∈range n,c i)/(n:ℝ)) atTop (𝓝 0)
    simpa using hh
  have hpos : 0<ε/(2*(M+1)) := by positivity
  filter_upwards [hc.eventually (gt_mem_nhds hpos),eventually_gt_atTop (0:ℕ)] with n hn hnpos
  have hnR : 0<(n:ℝ) := by exact_mod_cast hnpos
  have hpt : ∀ i,|a i-b i|≤ε/2+M*c i := by
    intro i
    unfold c
    split_ifs with h
    · simpa using (hbd i).trans (show M≤ε/2+M*1 by linarith)
    · have hh := not_or.mp h
      simpa using hN i (le_of_not_gt hh.1) hh.2
  have hsum : |∑ i∈range n,(a i-b i)|≤(n:ℝ)*(ε/2)+M*(∑ i∈range n,c i) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _=>hpt i).trans_eq ?_)
    rw [sum_add_distrib,Finset.sum_const,card_range,nsmul_eq_mul,←mul_sum]
  have havg : |average a n-average b n|≤ε/2+M*average c n := by
    unfold average
    rw [←sub_div,←sum_sub_distrib,abs_div,abs_of_pos hnR]
    apply (div_le_iff₀ hnR).mpr
    calc
      _ ≤ (n:ℝ)*(ε/2)+M*(∑ i∈range n,c i) := hsum
      _ = _ := by field_simp [hnR.ne']
  rw [Real.dist_eq,sub_zero]
  have hl := (lt_div_iff₀ (show 0<2*(M+1) by positivity)).mp hn
  have hc0 : 0≤average c n := by
    apply div_nonneg (sum_nonneg fun i _=>by unfold c; split_ifs <;> norm_num) hnR.le
  nlinarith only [havg,hl,hc0]

theorem prefix_agreement_ahead (x : ℕ→Ray) (l : ℕ) :
    ∃ N,∀ n≥N,¬Force n→∀ z∈Cylinder (enum x n),z∈PiNat.cylinder (x n) l := by
  obtain ⟨N,hN⟩:=eventually_all_below x (2^(l+1))
  refine ⟨N+1,fun n hn hf z hz=>?_⟩
  obtain ⟨j,rfl⟩ : ∃ j,n=j+1 := ⟨n-1,by omega⟩
  let h:=hist x j
  let y:=x (j+1)
  have he : enum x (j+1)=fallback h y := choose_unforced _ (by simpa [h] using hf)
  have hpre : l<missDepth h y := by
    by_contra! hle
    have hlt : node y (missDepth h y)<2^(l+1) :=
      (node_upper y _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
    have hm : node y (missDepth h y)∈h :=
      hist_mem_mono x (show N≤j by omega) (hN _ (node_pos y _) hlt)
    exact (Nat.find_spec (exists_ray_miss h y)) hm
  let d:=missDepth h y-1
  have hd : l≤d := by unfold d; omega
  have h1 : Extends (node y l) (anchor h y) := extends_node hd
  have h2 : Extends (anchor h y) (fallback h y) := by
    refine ⟨missZero h _ (anchor_pos h y),?_⟩
    unfold fallback zeros
    exact Nat.mul_div_cancel _ (by positivity)
  obtain ⟨k,hk⟩:=hz
  have h3 : Extends (node y l) (node z k) := by rw [hk,he]; exact extends_trans h1 h2
  obtain ⟨i,hi,hei⟩:=(extends_node_iff (node_pos y l)).mp h3
  have hil : i=l := node_level_unique hei
  subst i
  exact (node_eq_iff z y l).mp hei

-- The explicit topology from rankMetric is the original compact product.
theorem continuous_uniform_prefix (x : ℕ→Ray) {s : ℝ} (hs : 0<s)
    (f : Ray→ℝ) (hf : Continuous f) {ε : ℝ} (hε : 0<ε) :
    ∃ l,∀ y z : Ray,z∈PiNat.cylinder y l→|f z-f y|≤ε := by
  letI : MetricSpace Ray := rankMetric x hs
  letI : UniformSpace Ray := (rankMetric x hs).toUniformSpace
  have hu : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨η,hη,hηf⟩:=Metric.uniformContinuous_iff.mp hu ε hε
  have hh : Tendsto (fun n : ℕ=>((n:ℝ)+1)^(-(1/s))) atTop (𝓝 0) := by
    exact (tendsto_rpow_neg_atTop (one_div_pos.mpr hs)).comp
      (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ)))
  obtain ⟨l,hl⟩:=(hh.eventually (gt_mem_nhds hη)).exists
  refine ⟨l,fun y z hz=>?_⟩
  have hw : weight x s (vnode y l)≤((l:ℝ)+1)^(-(1/s)) := by
    unfold weight
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast rank_node_ge x y l) (neg_nonpos.mpr (one_div_nonneg.mpr hs.le))
  have hd := ((δ_le_weight_iff x hs y z l).mpr hz).trans (hw.trans hl.le)
  have hd' : dist z y<η := by
    change δ x s z y<η
    rw [δ_comm x s z y]
    exact (((δ_le_weight_iff x hs y z l).mpr hz).trans hw).trans_lt hl
  have hf' := hηf hd'
  rw [Real.dist_eq] at hf'
  exact hf'.le

structure Choice (x : ℕ→Ray) (s : ℝ) where
  plus : Vertex→Ray
  minus : Vertex→Ray
  plus_mem : ∀ v,plus v∈Cylinder v.val
  minus_mem : ∀ v,minus v∈Cylinder v.val
  realizes : ∀ v,δ x s (plus v) (minus v)=weight x s v

theorem choice_exists (x : ℕ→Ray) {s : ℝ} (hs : 0<s) : Nonempty (Choice x s) := by
  have h : ∀ v : Vertex,∃ a b : Ray,a∈Cylinder v.val ∧ b∈Cylinder v.val ∧ δ x s a b=weight x s v := by
    intro v
    obtain ⟨y,n,hv,hvn⟩:=cylinder_repr v
    let a := Function.update y n false
    let b := Function.update y n true
    have ha : a∈PiNat.cylinder y n := PiNat.update_mem_cylinder y n false
    have hb : b∈PiNat.cylinder y n := PiNat.update_mem_cylinder y n true
    have hab : a≠b := by intro h; have hh:=congrFun h n; simp [a,b] at hh
    have hf : PiNat.firstDiff a b=n := by
      apply le_antisymm
      · by_contra! h
        have hh := PiNat.apply_eq_of_lt_firstDiff h
        change a n=b n at hh; simp [a,b] at hh
      · exact (PiNat.mem_cylinder_iff_le_firstDiff hab n).mp (fun i hi=> (ha i hi).trans (hb i hi).symm)
    refine ⟨a,b,by rwa [hv],by rwa [hv],?_⟩
    rw [δ_ne x s hab,hf,node_eq_of_prefix ha,hvn]
  choose a b ha hb he using h
  exact ⟨⟨a,b,ha,hb,he⟩⟩

def endpointObs {x : ℕ→Ray} {s : ℝ} (τ : Choice x s) (f : Ray→ℝ) (n : ℕ) : ℝ :=
  (f (τ.plus (enumeration x n))+f (τ.minus (enumeration x n)))/2
theorem continuous_abs_bounded (f : Ray→ℝ) (hf : Continuous f) : ∃ M≥0,∀ y, |f y|≤M := by
  have h := (isCompact_univ.image hf.abs).bddAbove
  obtain ⟨M,hM⟩:=h
  exact ⟨max M 0,le_max_right _ _,fun y=>(hM ⟨y,mem_univ _,rfl⟩).trans (le_max_left _ _)⟩

theorem endpoint_bound {x : ℕ→Ray} {s : ℝ} (τ : Choice x s) (f : Ray→ℝ) {M : ℝ}
    (hM : ∀ y,|f y|≤M) (n : ℕ) : |endpointObs τ f n|≤M := by
  unfold endpointObs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  exact (abs_add_le ..).trans (by linarith [hM (τ.plus (enumeration x n)),hM (τ.minus (enumeration x n))])

theorem endpoint_average_difference (x : ℕ→Ray) {s : ℝ} (hs : 0<s) (τ : Choice x s)
    (f : Ray→ℝ) (hf : Continuous f) :
    Tendsto (fun n=>average (endpointObs τ f) n-average (f∘x) n) atTop (𝓝 0) := by
  obtain ⟨M,hM,hfb⟩:=continuous_abs_bounded f hf
  apply approx_sparse_diff _ _ (2*M) (by positivity)
  · intro i
    refine (abs_sub _ _).trans ?_
    change |endpointObs τ f i|+|f (x i)|≤2*M
    linarith [endpoint_bound τ f hfb i,hfb (x i)]
  · intro ε hε
    obtain ⟨l,hl⟩:=continuous_uniform_prefix x hs f hf hε
    obtain ⟨N,hN⟩:=prefix_agreement_ahead x l
    refine ⟨N,fun i hi hF=>?_⟩
    have ha := hl (x i) (τ.plus (enumeration x i)) (hN i hi hF _ (τ.plus_mem _))
    have hb := hl (x i) (τ.minus (enumeration x i)) (hN i hi hF _ (τ.minus_mem _))
    change |endpointObs τ f i-f (x i)|≤ε
    unfold endpointObs
    rw [show (f (τ.plus (enumeration x i))+f (τ.minus (enumeration x i)))/2-f (x i)=
      ((f (τ.plus (enumeration x i))-f (x i))+(f (τ.minus (enumeration x i))-f (x i)))/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact (abs_add_le ..).trans (by linarith)

-- Established empirical-measure convergence theorem, specialized to a
-- separable compact space (Varadarajan 1958), as a typed external input.
def GenericSequence (ν : Measure Ray) (x : ℕ→Ray) : Prop :=
  ∀ f : Ray→ℝ,Continuous f→Tendsto (average (f∘x)) atTop (𝓝 (∫ y,f y ∂ν))
def VaradarajanInput : Prop :=
  ∀ ν : Measure Ray,IsProbabilityMeasure ν→∃ x : ℕ→Ray,GenericSequence ν x

theorem endpoint_average_limit {ν : Measure Ray} {x : ℕ→Ray} {s : ℝ} (hs : 0<s)
    (hx : GenericSequence ν x) (τ : Choice x s) (f : Ray→ℝ) (hf : Continuous f) :
    Tendsto (average (endpointObs τ f)) atTop (𝓝 (∫ y,f y ∂ν)) := by
  have hh := (endpoint_average_difference x hs τ f hf).add (hx f hf)
  simpa only [sub_add_cancel,zero_add] using hh

-- The original counterexample needs no generic-sequence external input:
-- a constant target gives the Dirac probability law directly.
theorem generic_constant (y : Ray) : GenericSequence (Measure.dirac y) (fun _=>y) := by
  intro f hf
  have h : Tendsto (average (f∘(fun _ : ℕ=>y))) atTop (𝓝 (f y)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp [average,Finset.sum_const,show (n:ℝ)≠0 by exact_mod_cast hn.ne']
  simpa [integral_dirac,_root_.Continuous.aestronglyMeasurable hf] using h

#print axioms approx_sparse_diff
#print axioms prefix_agreement_ahead
#print axioms choice_exists
#print axioms endpoint_average_limit
#print axioms generic_constant
end
end PB

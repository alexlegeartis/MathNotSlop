import RankMetric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
open Set Filter Function MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology BigOperators
namespace PB
noncomputable section

instance rayBorelOriginal : BorelSpace Ray := by
  change BorelSpace (ℕ→Bool)
  infer_instance

def EventualZero : Set Ray := {y | ∃ n : ℕ,∀ i≥n,y i=false}
def zeroFinish (n : ℕ) (u : Fin n→Bool) : Ray := fun i=>if h:i<n then u ⟨i,h⟩ else false
theorem eventualZero_countable : EventualZero.Countable := by
  apply (Set.countable_iUnion (fun n : ℕ=>Set.countable_range (zeroFinish n))).mono
  rintro y ⟨n,hy⟩
  apply Set.mem_iUnion.mpr
  refine ⟨n,⟨fun i=>y i,?_⟩⟩
  funext i
  unfold zeroFinish
  split_ifs with h
  · rfl
  · exact (hy i (by omega)).symm

def smallCover (x : ℕ→Ray) (n i : ℕ) : Set Ray :=
  Cylinder (child (enumeration x (n+i)) true).val

theorem smallCover_covers (x : ℕ→Ray) (n : ℕ) : EventualZeroᶜ⊆⋃ i : ℕ,smallCover x n i := by
  intro y hy
  have he : ∃ m≥n,y m=true := by
    by_contra! h
    apply hy
    refine ⟨n,fun i hi=>?_⟩
    cases hh:y i
    · rfl
    · exact False.elim (h i hi hh)
  obtain ⟨m,hm,hy⟩:=he
  let v:=vnode y m
  let k:=rank x v-1
  have hmk : m≤k := by
    have hh := rank_node_ge x y m
    change m+1≤rank x v at hh
    unfold k; omega
  have hk : n≤k := hm.trans hmk
  have hv : enumeration x k=v := by
    apply Subtype.ext
    exact enum_rank x v
  apply Set.mem_iUnion.mpr
  refine ⟨k-n,?_⟩
  unfold smallCover
  rw [show n+(k-n)=k by omega,hv]
  have hc : child v true=vnode y (m+1) := by rw [vnode_child,hy]
  rw [hc]
  exact ⟨m+1,rfl⟩

theorem smallCover_diam_bound (x : ℕ→Ray) {s : ℝ} (hs : 0<s) (n i : ℕ) :
    letI := rankMetric x hs
    Metric.ediam (smallCover x n i)≤ENNReal.ofReal (((n:ℝ)+1)^(-(1/s))) := by
  letI := rankMetric x hs
  unfold smallCover
  rw [cylinder_diameter x hs]
  apply ENNReal.ofReal_le_ofReal
  unfold weight
  apply Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.mpr (one_div_nonneg.mpr hs.le))
  have hr:=rank_child_lt x (enumeration x (n+i)) true
  rw [rank_enum] at hr
  exact_mod_cast (show n+1≤rank x (child (enumeration x (n+i)) true) by omega)

theorem right_weight_power_bound (x : ℕ→Ray) {s a : ℝ} (hs : 0<s) (ha : 0<a) (i : ℕ) :
    (weight x s (child (enumeration x i) true))^a ≤ (2^(-(a/s)):ℝ)^(i+1) := by
  have hr := rank_right_delay x (enumeration x i)
  rw [rank_enum] at hr
  unfold weight
  rw [←Real.rpow_mul (by exact_mod_cast (rank_pos x _).le)]
  have he : -(1/s)*a= -(a/s) := by ring
  rw [he]
  have hq : (0:ℝ)<(2:ℝ)^(i+1) := by positivity
  have hb : (2:ℝ)^(i+1)≤(rank x (child (enumeration x i) true):ℝ) := by exact_mod_cast hr
  calc
    _ ≤ ((2:ℝ)^(i+1))^(-(a/s)) :=
      Real.rpow_le_rpow_of_nonpos hq hb (neg_nonpos.mpr (div_nonneg ha.le hs.le))
    _ = _ := by rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]

theorem geo_lt_one {s a : ℝ} (hs : 0<s) (ha : 0<a) : (2:ℝ)^(-(a/s))<1 := by
  simpa only [Real.one_rpow] using Real.rpow_lt_rpow_of_neg (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<2) (neg_neg_of_pos (div_pos ha hs))

theorem right_cost_summable (x : ℕ→Ray) {s a : ℝ} (hs : 0<s) (ha : 0<a) :
    letI := rankMetric x hs
    (∑' i : ℕ,(Metric.ediam (smallCover x 0 i))^a)≠∞ := by
  letI := rankMetric x hs
  let q := ENNReal.ofReal ((2:ℝ)^(-(a/s)))
  have hq : q<1 := by unfold q; exact (ENNReal.ofReal_lt_one).mpr (geo_lt_one hs ha)
  have hc : ∀ i,(Metric.ediam (smallCover x 0 i))^a≤q^(i+1) := by
    intro i
    unfold smallCover
    unfold q
    rw [zero_add,cylinder_diameter x hs,ENNReal.ofReal_rpow_of_pos (weight_pos x s _),←ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _)]
    exact ENNReal.ofReal_le_ofReal (right_weight_power_bound x hs ha i)
  apply ne_of_lt
  calc
    _ ≤ ∑' i : ℕ,q^(i+1) := ENNReal.tsum_le_tsum hc
    _ = q*(1-q)⁻¹ := ENNReal.tsum_geometric_add_one q
    _ < ∞ := ENNReal.mul_lt_top (hq.trans ENNReal.one_lt_top) (by
      apply ENNReal.inv_lt_top.mpr
      exact tsub_pos_of_lt hq)

theorem small_cover_cost_tends_zero (x : ℕ→Ray) {s a : ℝ} (hs : 0<s) (ha : 0<a) :
    letI := rankMetric x hs
    Tendsto (fun n=>∑' i : ℕ,(Metric.ediam (smallCover x n i))^a) atTop (𝓝 0) := by
  letI := rankMetric x hs
  have h := ENNReal.tendsto_sum_nat_add (fun i : ℕ=>(Metric.ediam (smallCover x 0 i))^a) (right_cost_summable x hs ha)
  apply h.congr'
  exact Eventually.of_forall fun n=>by
    apply tsum_congr
    intro i
    have he : smallCover x 0 (i+n)=smallCover x n i := by simp [smallCover,add_comm i n]
    rw [he]

theorem infinite_one_hausdorff_zero (x : ℕ→Ray) {s a : ℝ} (hs : 0<s) (ha : 0<a) :
    letI := rankMetric x hs
    μH[a] (EventualZeroᶜ)=0 := by
  letI := rankMetric x hs
  let r : ℕ→ℝ≥0∞ := fun n=>ENNReal.ofReal (((n:ℝ)+1)^(-(1/s)))
  have hr : Tendsto r atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (one_div_pos.mpr hs)).comp
      (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ)))
    have hh' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
    simpa [r,Function.comp_def] using hh'
  have h := hausdorffMeasure_le_liminf_tsum a EventualZeroᶜ r hr (smallCover x)
    (Eventually.of_forall (fun n i=>smallCover_diam_bound x hs n i))
    (Eventually.of_forall (smallCover_covers x))
  rw [(small_cover_cost_tends_zero x hs ha).liminf_eq] at h
  exact le_antisymm h bot_le

theorem all_positive_hausdorff_zero (x : ℕ→Ray) {s a : ℝ} (hs : 0<s) (ha : 0<a) :
    letI := rankMetric x hs
    μH[a] (Set.univ : Set Ray)=0 := by
  letI := rankMetric x hs
  letI := nullSingletonClass_hausdorff Ray ha
  have h0 := eventualZero_countable.measure_zero (μH[a] : Measure Ray)
  have h1 := infinite_one_hausdorff_zero x hs ha
  rw [←Set.union_compl_self EventualZero]
  exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [h0,h1,add_zero])) bot_le

-- Hausdorff dimension in the usual nonnegative-power convention.
def HausdorffDim {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (A : Set Y) : ℝ :=
  sInf {a : ℝ | 0≤a ∧ (μH[a] : Measure Y) A=0}
theorem hausdorff_dim_zero (x : ℕ→Ray) {s : ℝ} (hs : 0<s) :
    letI := rankMetric x hs
    HausdorffDim (Set.univ : Set Ray)=0 := by
  letI := rankMetric x hs
  let U := {a : ℝ | 0≤a ∧ (μH[a] : Measure Ray) (Set.univ : Set Ray)=0}
  have hn : U.Nonempty := ⟨1,zero_le_one,all_positive_hausdorff_zero x hs zero_lt_one⟩
  have hbb : BddBelow U := ⟨0,fun _ h=>h.1⟩
  change sInf U=0
  refine le_antisymm ?_ (le_csInf hn (fun _ h=>h.1))
  by_contra! hpos
  let a := sInf U/2
  have ha : 0<a := by unfold a; linarith
  have hau : a∈U := ⟨ha.le,all_positive_hausdorff_zero x hs ha⟩
  have he := csInf_le hbb hau
  unfold a at he; linarith

#print axioms eventualZero_countable
#print axioms all_positive_hausdorff_zero
#print axioms hausdorff_dim_zero
end
end PB

import GeneralIntegrator
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval BigOperators
namespace KDC

namespace Partition
noncomputable def taggedSumFor {P : Data} (Q : Partition P) (u f : ℝ→ℝ) : ℝ :=
  ∑ i : Fin Q.n,f (Q.tag i)*(u (Q.p (i.val+1))-u (Q.p i.val))
noncomputable def tagValue {P : Data} (Q : Partition P) (f : ℝ→ℝ) (i : ℕ) :=
  if hi : i<Q.n then f (Q.tag ⟨i,hi⟩) else 0
end Partition

def HasRSIntegralFor (P : Data) (u f : ℝ→ℝ) (v : ℝ) : Prop :=
  ∀ ε>0, ∃ δ>0, ∀ Q : Partition P,
    (∀ i : Fin Q.n,Q.p (i.val+1)-Q.p i.val<δ) → |Q.taggedSumFor u f-v|<ε

theorem discrete_parts (x d : ℕ→ℝ) (n : ℕ) (h0 : d 0=0) (hn : d n=0) :
    (∑ i∈Finset.range n,x i*(d i-d (i+1))) =
      ∑ i∈Finset.range n,(x (i+1)-x i)*d (i+1) := by
  have he (i : ℕ) : x i*(d i-d (i+1)) =
      (x i*d i-x (i+1)*d (i+1))+(x (i+1)-x i)*d (i+1) := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  have hs : (∑ i∈Finset.range n,(x i*d i-x (i+1)*d (i+1))) =
      -(∑ i∈Finset.range n,(x (i+1)*d (i+1)-x i*d i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs,Finset.sum_range_sub (fun i=>x i*d i),h0,hn]
  ring

theorem sum_node_mass_le (P : Data) (R : Partition P) :
    (∑ i∈Finset.range R.n,P.ν.real {R.p (i+1)})≤M P := by
  have hdis : PairwiseDisjoint (↑(Finset.range R.n)) (fun i=>({R.p (i+1)}:Set ℝ)) := by
    intro i hi j hj hij
    change i∈Finset.range R.n at hi
    change j∈Finset.range R.n at hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    apply disjoint_singleton.mpr
    intro he
    rcases lt_or_gt_of_ne hij with h|h
    · exact (ne_of_lt (R.strict ⟨Nat.zero_le _,hi'⟩ ⟨Nat.zero_le _,hj'⟩ (Nat.succ_lt_succ h))) he
    · exact (ne_of_gt (R.strict ⟨Nat.zero_le _,hj'⟩ ⟨Nat.zero_le _,hi'⟩ (Nat.succ_lt_succ h))) he
  rw [← measureReal_biUnion_finset hdis (fun i _=>measurableSet_singleton _)]
  exact measureReal_mono (subset_univ _)

theorem tagValue_eq {P : Data} (R : Partition P) (f : ℝ→ℝ) (i : Fin R.n) :
    R.tagValue f i.val=f (R.tag i) := by simp [Partition.tagValue,i.isLt]

theorem tagged_difference (P : Data) (u f : ℝ→ℝ) (hu : MonotoneOn u (I P))
    (hm : u P.a<u P.b) (R : Partition (dataOfIntegrator P u hu hm)) :
    R.taggedSumFor u f-R.taggedSum f =
      ∑ i∈Finset.range R.n,(R.tagValue f (i+1)-R.tagValue f i)*
        (cumulative (dataOfIntegrator P u hu hm) (R.p (i+1))-(u (R.p (i+1))-u P.a)) := by
  let Q := dataOfIntegrator P u hu hm
  let d : ℕ→ℝ := fun i=>cumulative Q (R.p i)-(u (R.p i)-u P.a)
  have h0 : d 0=0 := by
    unfold d
    rw [R.first]
    change cumulative Q Q.a-(u P.a-u P.a)=0
    simp [cumulative_a]
  have hn : d R.n=0 := by
    unfold d
    rw [R.last,cumulative_b]
    change M (dataOfIntegrator P u hu hm)-(u P.b-u P.a)=0
    rw [dataOfIntegrator_mass,sub_self]
  change R.taggedSumFor u f-R.taggedSum f = ∑ i∈Finset.range R.n,(R.tagValue f (i+1)-R.tagValue f i)*d (i+1)
  rw [← discrete_parts _ _ _ h0 hn]
  unfold Partition.taggedSumFor Partition.taggedSum
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i : Fin R.n,R.tagValue f i.val*(d i.val-d (i.val+1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [tagValue_eq]
      unfold d
      ring
    _ = _ := by
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]

theorem tagged_difference_bound (P : Data) (u f : ℝ→ℝ) (hu : MonotoneOn u (I P))
    (hm : u P.a<u P.b) (R : Partition (dataOfIntegrator P u hu hm))
    {ρ ε : ℝ} (hε : 0≤ε)
    (hmesh : ∀ i : Fin R.n,R.p (i.val+1)-R.p i.val<ρ/2)
    (hclose : ∀ x∈I P,∀ y∈I P,dist x y<ρ→dist (f x) (f y)≤ε) :
    |R.taggedSumFor u f-R.taggedSum f|≤ε*M (dataOfIntegrator P u hu hm) := by
  let Q := dataOfIntegrator P u hu hm
  let d : ℕ→ℝ := fun i=>cumulative Q (R.p i)-(u (R.p i)-u P.a)
  have hδ (i : ℕ) (hi : i<R.n) : 0≤d (i+1) ∧ d (i+1)≤Q.ν.real {R.p (i+1)} :=
    integrator_discrepancy P u hu hm (R.node_mem hi)
  have hn : d R.n=0 := by
    unfold d
    rw [R.last,cumulative_b]
    change M (dataOfIntegrator P u hu hm)-(u P.b-u P.a)=0
    rw [dataOfIntegrator_mass,sub_self]
  rw [tagged_difference P u f hu hm R]
  change |∑ i∈Finset.range R.n,(R.tagValue f (i+1)-R.tagValue f i)*d (i+1)|≤ε*M Q
  calc
    _ ≤ ∑ i∈Finset.range R.n,|(R.tagValue f (i+1)-R.tagValue f i)*d (i+1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈Finset.range R.n,ε*Q.ν.real {R.p (i+1)} := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      by_cases hlast : i+1<R.n
      · let j : Fin R.n := ⟨i,hi'⟩
        let k : Fin R.n := ⟨i+1,hlast⟩
        have hdist : dist (R.tag k) (R.tag j)<ρ := by
          have hj := R.tag_mem j
          have hk := R.tag_mem k
          have h1 := hmesh j
          have h2 := hmesh k
          change R.p i≤R.tag j ∧ R.tag j≤R.p (i+1) at hj
          change R.p (i+1)≤R.tag k ∧ R.tag k≤R.p (i+1+1) at hk
          change R.p (i+1)-R.p i<ρ/2 at h1
          change R.p (i+1+1)-R.p (i+1)<ρ/2 at h2
          rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hj.2.trans hk.1))]
          linarith [hj.1,hk.2]
        have hh := hclose _ (R.tag_in_I k) _ (R.tag_in_I j) hdist
        change |f (R.tag k)-f (R.tag j)|≤ε at hh
        have h1 := hδ i hi'
        rw [show R.tagValue f (i+1)=f (R.tag k) from tagValue_eq R f k,
          show R.tagValue f i=f (R.tag j) from tagValue_eq R f j,abs_mul,abs_of_nonneg h1.1]
        exact mul_le_mul hh h1.2 h1.1 hε
      · have he : i+1=R.n := by omega
        rw [he,hn,mul_zero,abs_zero]
        exact mul_nonneg hε measureReal_nonneg
    _ = ε*(∑ i∈Finset.range R.n,Q.ν.real {R.p (i+1)}) := by rw [Finset.mul_sum]
    _ ≤ ε*M Q := mul_le_mul_of_nonneg_left (sum_node_mass_le Q R) hε

theorem arbitrary_RiemannStieltjes (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P))
    (hm : u P.a<u P.b) {f : ℝ→ℝ} (hf : ContinuousOn f (I P)) :
    HasRSIntegralFor (dataOfIntegrator P u hu hm) u f
      (∫ t,f t ∂uMeasure P u hu) := by
  let Q := dataOfIntegrator P u hu hm
  intro ε hε
  have hsmall : 0<ε/(4*M Q) := div_pos hε (by linarith [M_pos Q])
  obtain ⟨ρ,hρ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((I_compact P).uniformContinuousOn_of_continuous hf) _ hsmall
  obtain ⟨δ,hδ,hcanon⟩ := cumulative_RiemannStieltjes Q hf (ε/2) (half_pos hε)
  refine ⟨min δ (ρ/2),lt_min hδ (half_pos hρ),?_⟩
  intro R hmesh
  have h1 := tagged_difference_bound P u f hu hm R hsmall.le
    (fun i=>(hmesh i).trans_le (min_le_right _ _)) (fun x hx y hy h=> (hclose x hx y hy h).le)
  have h2 := hcanon R (fun i=>(hmesh i).trans_le (min_le_left _ _))
  have he : ε/(4*M Q)*M Q=ε/4 := by field_simp [ne_of_gt (M_pos Q)]
  rw [he] at h1
  have hh := abs_add_le (R.taggedSumFor u f-R.taggedSum f) (R.taggedSum f-(∫ t,f t ∂Q.ν))
  rw [show R.taggedSumFor u f-R.taggedSum f+(R.taggedSum f-(∫ t,f t ∂Q.ν))=
       R.taggedSumFor u f-(∫ t,f t ∂Q.ν) by ring] at hh
  exact hh.trans_lt (by linarith)

theorem HasRSIntegralFor_unique (P : Data) {u f : ℝ→ℝ} {v w : ℝ}
    (hv : HasRSIntegralFor P u f v) (hw : HasRSIntegralFor P u f w) : v=w := by
  by_contra hne
  let ε := |v-w|/3
  have he : 0<ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨δv,hδv,hv'⟩ := hv _ he
  obtain ⟨δw,hδw,hw'⟩ := hw _ he
  obtain ⟨Q,hQ⟩ := exists_fine_partition P (min δv δw) (lt_min hδv hδw)
  have h1 := hv' Q (fun i=>(hQ i).trans_le (min_le_left _ _))
  have h2 := hw' Q (fun i=>(hQ i).trans_le (min_le_right _ _))
  have hh := abs_add_le (v-Q.taggedSumFor u f) (Q.taggedSumFor u f-w)
  rw [show v-Q.taggedSumFor u f+(Q.taggedSumFor u f-w)=v-w by ring,
    abs_sub_comm v (Q.taggedSumFor u f)] at hh
  unfold ε at h1 h2
  linarith [abs_nonneg (v-w)]

#print axioms arbitrary_RiemannStieltjes
#print axioms HasRSIntegralFor_unique
end KDC

import DensityBase
open Set Filter Function MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal Topology BigOperators
namespace PB
noncomputable section
variable {C : Type*} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
variable (T : CylinderSystem C) (μ : Measure C) (s : ℝ)

def Good (U : Set C) (q r : ℝ≥0∞) (i : ℕ) : Prop :=
  T.cyl i⊆U ∧ ediam (T.cyl i)≤r ∧ q*cost T s i≤μ (T.cyl i)
def MaximalGood (U : Set C) (q r : ℝ≥0∞) (i : ℕ) : Prop :=
  Good T μ s U q r i ∧ ∀ j,Good T μ s U q r j→T.cyl i⊆T.cyl j→j=i
def maxCover (U : Set C) (q r : ℝ≥0∞) (i : ℕ) : Set C := by
  classical
  exact if MaximalGood T μ s U q r i then T.cyl i else ∅

theorem maximal_exists {U : Set C} {q r : ℝ≥0∞} {i : ℕ} (hi : Good T μ s U q r i) :
    ∃ j,MaximalGood T μ s U q r j ∧ T.cyl i⊆T.cyl j := by
  let S : Set ℕ := {j | Good T μ s U q r j ∧ T.cyl i⊆T.cyl j}
  have hf : S.Finite := (T.finite_ancestors i).subset (fun j h=>h.2)
  have hn : S.Nonempty := ⟨i,hi,subset_rfl⟩
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image (fun k=>ediam (T.cyl k)) hf hn
  refine ⟨j,⟨hj.1,fun k hk hsub=>?_⟩,hj.2⟩
  by_contra hn
  have hh : k∈S := ⟨hk,hj.2.trans hsub⟩
  exact not_lt_of_ge (hmax k hh) (T.strict_diam j k hsub (Ne.symm hn))

theorem good_covers {A U : Set C} (hAU : A⊆U) (ho : IsOpen U)
    {q r : ℝ≥0∞} (hr : 0<r) (hA : ∀ x∈A,q<L T μ s x) :
    A⊆⋃ i,maxCover T μ s U q r i := by
  classical
  intro x hx
  obtain ⟨ε,hε,hebb⟩:=EMetric.isOpen_iff.mp ho x (hAU hx)
  obtain ⟨n,hn⟩:=(rho_zero.eventually (gt_mem_nhds (lt_min hr hε))).exists
  obtain ⟨i,hxi,hdi,hd⟩:=high_small T μ s (hA x hx) (rho_pos n)
  have hsub : T.cyl i⊆U := by
    intro y hy
    apply hebb
    exact (edist_le_ediam_of_mem hy hxi).trans_lt (hdi.trans_lt (hn.trans_le (min_le_right _ _)))
  have hi : Good T μ s U q r i :=
    ⟨hsub,hdi.trans (hn.le.trans (min_le_left _ _)),(high_cost_lt T μ s hd).le⟩
  obtain ⟨j,hj,hij⟩:=maximal_exists T μ s hi
  exact mem_iUnion.mpr ⟨j,by simp [maxCover,hj,hij hxi]⟩

theorem maxCover_disjoint (U : Set C) (q r : ℝ≥0∞) :
    Pairwise (Disjoint on (maxCover T μ s U q r)) := by
  classical
  intro i j hij
  unfold Function.onFun maxCover
  split_ifs with hi hj hj
  · by_contra hn
    rcases T.nested i j hn with h|h
    · exact hij (hi.2 j hj.1 h).symm
    · exact hij (hj.2 i hi.1 h)
  · exact disjoint_empty _
  · exact empty_disjoint _
  · simp
theorem maxCover_measurable (U : Set C) (q r : ℝ≥0∞) (i : ℕ) :
    MeasurableSet (maxCover T μ s U q r i) := by
  classical
  unfold maxCover
  split_ifs
  · exact (T.clopen i).1.measurableSet
  · exact MeasurableSet.empty
theorem maxCover_diam (U : Set C) (q r : ℝ≥0∞) (i : ℕ) :
    ediam (maxCover T μ s U q r i)≤r := by
  classical
  unfold maxCover
  split_ifs with h
  · exact h.1.2.1
  · simp
theorem maxCover_subset (U : Set C) (q r : ℝ≥0∞) (i : ℕ) :
    maxCover T μ s U q r i⊆U := by
  classical
  unfold maxCover
  split_ifs with h
  · exact h.1.1
  · simp
theorem maxCover_cost (U : Set C) {q r : ℝ≥0∞} (hq : 0<q) (hqf : q<∞) (i : ℕ) :
    (⨆ _ : (maxCover T μ s U q r i).Nonempty,ediam (maxCover T μ s U q r i)^s)≤
      μ (maxCover T μ s U q r i)/q := by
  classical
  unfold maxCover
  split_ifs with h
  · apply iSup_le
    intro _
    apply (ENNReal.le_div_iff_mul_le (.inl hq.ne') (.inl hqf.ne)).mpr
    rw [mul_comm]
    exact h.1.2.2
  · simp

theorem hausdorff_le_open_div {A U : Set C} (hAU : A⊆U) (ho : IsOpen U)
    {q : ℝ≥0∞} (hq : 0<q) (hqf : q<∞) (hA : ∀ x∈A,q<L T μ s x) :
    (μH[s] : Measure C) A≤μ U/q := by
  classical
  rw [hausdorffMeasure_apply]
  apply iSup₂_le
  intro r hr
  let F := maxCover T μ s U q r
  have hcover : A⊆⋃ i,F i := good_covers T μ s hAU ho hr hA
  have hdiam : ∀ i,ediam (F i)≤r := maxCover_diam T μ s U q r
  refine iInf₂_le_of_le F hcover (iInf_le_of_le hdiam ?_)
  calc
    _ ≤ ∑' i,μ (F i)/q := ENNReal.tsum_le_tsum (maxCover_cost T μ s U hq hqf)
    _ = μ (⋃ i,F i)/q := by rw [measure_iUnion (maxCover_disjoint T μ s U q r) (maxCover_measurable T μ s U q r)]; simp [div_eq_mul_inv,ENNReal.tsum_mul_right,F]
    _ ≤ _ := ENNReal.div_le_div_right (measure_mono (iUnion_subset (maxCover_subset T μ s U q r))) q

-- Upper local comparison at large limsup density: actual Hausdorff measure,
-- exact constant (no Besicovitch doubling factor).
theorem high_comparison [OuterRegular μ] {A : Set C}
    {q : ℝ≥0∞} (hq : 0<q) (hqf : q<∞) (hA : ∀ x∈A,q<L T μ s x) :
    q*(μH[s] : Measure C) A≤μ A := by
  by_contra! h
  obtain ⟨U,hAU,ho,hU⟩:=A.exists_isOpen_lt_of_lt (μ:=μ) _ h
  have hle := hausdorff_le_open_div T μ s hAU ho hq hqf hA
  have hle' := (ENNReal.le_div_iff_mul_le (.inl hq.ne') (.inl hqf.ne)).mp hle
  exact not_lt_of_ge (by rwa [mul_comm] at hle') hU

#print axioms high_comparison
end
end PB

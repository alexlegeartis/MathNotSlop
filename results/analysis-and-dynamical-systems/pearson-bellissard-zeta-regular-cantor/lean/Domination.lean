import Original
open Set Filter Function Finset MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal Topology BigOperators
namespace PB
noncomputable section
variable {C : Type*} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
variable (T : CylinderSystem C) (μ : Measure C) {s : ℝ} [OuterRegular μ]

-- Bound on cylinders extends to all sets, without assuming Hausdorff
-- outer regularity or finiteness in advance.
theorem cylinder_domination (d : ℝ≥0∞) (hfin : d≠∞)
    (hd : ∀ i,(μH[s] : Measure C) (T.cyl i)≤d*μ (T.cyl i)) :
    ∀ A : Set C,(μH[s] : Measure C) A≤d*μ A := by
  let lam : Measure C := μH[s]
  have hU (U : Set C) (hopen : IsOpen U) : lam U≤d*μ U := by
    let F := maxCover T μ s U 0 ∞
    have hu : U=⋃ i,F i := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ε,hε,hebb⟩:=EMetric.isOpen_iff.mp hopen x hx
        obtain ⟨n,hn⟩:=(rho_zero.eventually (gt_mem_nhds hε)).exists
        obtain ⟨i,hi,hdiam⟩:=T.small x (rho n) (rho_pos n)
        have hsub : T.cyl i⊆U := by
          intro y hy
          apply hebb
          exact (edist_le_ediam_of_mem hy hi).trans_lt (hdiam.trans_lt hn)
        have hg : Good T μ s U 0 ∞ i := ⟨hsub,le_top,by simp⟩
        obtain ⟨j,hj,hij⟩:=maximal_exists T μ s hg
        exact mem_iUnion.mpr ⟨j,by simp [F,maxCover,hj,hij hi]⟩
      · exact iUnion_subset (maxCover_subset T μ s U 0 ∞)
    have hF (i : ℕ) : lam (F i)≤d*μ (F i) := by
      classical
      unfold F maxCover
      split_ifs
      · exact hd i
      · simp
    rw [hu,measure_iUnion (maxCover_disjoint T μ s U 0 ∞) (maxCover_measurable T μ s U 0 ∞),
      measure_iUnion (maxCover_disjoint T μ s U 0 ∞) (maxCover_measurable T μ s U 0 ∞),←ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hF
  intro A
  by_contra! h
  have hdpos : d≠0 := by
    intro he
    have hh := hU univ isOpen_univ
    rw [he,zero_mul] at hh
    exact not_lt_of_ge ((measure_mono (subset_univ A)).trans hh) (by simpa [he] using h)
  have hq : μ A<lam A/d := by
    apply (ENNReal.lt_div_iff_mul_lt (.inl hdpos) (.inl hfin)).mpr
    simpa [mul_comm] using h
  obtain ⟨U,hAU,ho,hlt⟩:=A.exists_isOpen_lt_of_lt (μ:=μ) _ hq
  have hle := (measure_mono hAU).trans (hU U ho)
  exact not_lt_of_ge hle (by simpa [mul_comm] using
    (ENNReal.lt_div_iff_mul_lt (.inl hdpos) (.inl hfin)).mp hlt)

theorem finite_domination_criterion [IsProbabilityMeasure μ] {d : ℝ≥0∞}
    (hd : d≠∞) (hs : 0<s)
    (hdom : ∀ A : Set C,(μH[s] : Measure C) A≤d*μ A) :
    (0<(μH[s] : Measure C) (Set.univ : Set C) ∧
      (μH[s] : Measure C) (Set.univ : Set C)<∞ ∧
      μ=((μH[s] : Measure C) (Set.univ : Set C))⁻¹•(μH[s] : Measure C)) ↔
    (∃ c : ℝ≥0∞,0<c ∧ c<∞ ∧ μ {x | L T μ s x≠c}=0) := by
  let lam : Measure C := μH[s]
  have hzero : lam {x | L T μ s x=0}=0 := by
    let A : Set C := {x | L T μ s x=0}
    have hA : MeasurableSet A := measurableSet_eq_fun (L_measurable T μ s) measurable_const
    have H (n : ℕ) : μ A≤rho n*lam A :=
      low_comparison T μ hs hA (rho_pos n) ENNReal.ofReal_lt_top (fun x hx=>by rw [hx];exact rho_pos n)
    have hfin : lam A<∞ := (hdom A).trans_lt (ENNReal.mul_lt_top hd.lt_top (measure_lt_top _ _))
    have ht : Tendsto (fun n=>rho n*lam A) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const rho_zero (b:=lam A) (.inr hfin.ne)
    have hμ : μ A=0 := le_bot_iff.mp (ge_of_tendsto ht (Eventually.of_forall H))
    exact le_bot_iff.mp (by simpa [hμ] using hdom A)
  rw [normalized_Hausdorff_iff T μ hs]
  change (μH[s] : Measure C) {x | L T μ s x=0}=0 at hzero
  simp [hzero]

#print axioms cylinder_domination
#print axioms finite_domination_criterion
end
end PB

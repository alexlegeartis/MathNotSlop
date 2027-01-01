import Kernel

noncomputable section
open Filter Finset Set Real MeasureTheory Metric
open scoped BigOperators Topology ENNReal InnerProductSpace
namespace SplitLimit
lemma scalar_integrals_limit {A:Type} [MeasurableSpace A] {d:ℕ} {μ:Measure RootSpace} {κ:RootSpace→ℕ→Measure A}
    {a:RootSpace→ℕ→ℝ} {F:A→E d} (ha:CoeffOK μ a) (hf:ChildOK κ F):
    Tendsto (fun n:ℕ=>∫ r,scalarSum a κ F (range n) r ∂μ) atTop (𝓝 (∫ r,scalarTotal a κ F r ∂μ)):=by
  obtain ⟨M,hM,H⟩:=hf.uniform
  have HS:∀ᵐ r ∂μ,Summable (fun i=>(a r i)^2*childMoment κ F r i):=by
    filter_upwards [ha.summable] with r hr
    exact Summable.of_nonneg_of_le (fun i=>mul_nonneg (sq_nonneg _) (childMoment_nonneg κ F r i)) (fun i=>mul_le_mul_of_nonneg_left (H r i) (sq_nonneg _)) (hr.mul_right M)
  obtain ⟨hint,hints⟩:=scalar_integrable ha hf
  apply tendsto_integral_of_dominated_convergence (scalarTotal a κ F) (fun n=>(hints _).aestronglyMeasurable) hint
  · intro n; filter_upwards [HS] with r hr
    unfold scalarSum scalarTotal
    rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun i _=>mul_nonneg (sq_nonneg _) (childMoment_nonneg κ F r i)))]
    exact hr.sum_le_tsum _ (fun i _=>mul_nonneg (sq_nonneg _) (childMoment_nonneg κ F r i))
  · filter_upwards [HS] with r hr; exact hr.hasSum.tendsto_sum_nat
lemma finiteSum_diff {A:Type} {d:ℕ} (a:RootSpace→ℕ→ℝ) (F:A→E d) {m n:ℕ} (hm:m≤n):
    (fun w=>finiteSum a F (range n) w-finiteSum a F (range m) w) = finiteSum a F (range n\range m):=by
  funext w; unfold finiteSum
  have H:=sum_sdiff (f:=fun i=>a w.1 i • F (w.2 i)) (range_mono hm)
  exact (sub_eq_iff_eq_add).mpr H.symm
lemma scalarSum_diff {A:Type} [MeasurableSpace A] {d:ℕ} (a:RootSpace→ℕ→ℝ) (κ:RootSpace→ℕ→Measure A) (F:A→E d) {m n:ℕ} (hm:m≤n):
    scalarSum a κ F (range n\range m)=fun r=>scalarSum a κ F (range n) r-scalarSum a κ F (range m) r:=by
  funext r; unfold scalarSum
  have H:=sum_sdiff (f:=fun i=>(a r i)^2*childMoment κ F r i) (range_mono hm); linarith

-- The countably many terms are built from finite conditional variances;
-- completeness in ordinary L² is the only infinite-dimensional input.
theorem series_exists (pf:ProductFacts) (lf:L2Facts) {A:Type} [MeasurableSpace A] {d:ℕ}
    {μ:Measure RootSpace} {κ:RootSpace→ℕ→Measure A} {joint:Measure (RootSpace×(ℕ→A))}
    (hj:CondProduct μ κ joint) {a:RootSpace→ℕ→ℝ} {F:A→E d} (ha:CoeffOK μ a) (hf:ChildOK κ F):
    ∃ S,L2Limit joint (fun n=>finiteSum a F (range n)) S ∧
      (∫ w,S w ∂joint)=0 ∧ L2norm joint S=Real.sqrt (∫ r,scalarTotal a κ F r ∂μ):=by
  let X:=fun n:ℕ=>finiteSum a F (range n)
  have HX (s:Finset ℕ):=pf.finite_variance μ κ joint hj a F ha hf s
  have hOK (n:ℕ):L2OK joint (X n):=(HX _).1
  have HI:=scalar_integrals_limit ha hf
  obtain ⟨_,hints⟩:=scalar_integrable ha hf
  have Hcauchy:∀ ε:ℝ,0<ε→∃ N:ℕ,∀ n≥N,∀ m≥N,L2norm joint (fun w=>X n w-X m w)<ε:=by
    intro ε hε
    obtain ⟨N,hN⟩:=eventually_atTop.mp (Metric.tendsto_nhds.mp HI (ε^2/4) (by positivity))
    refine ⟨N,?_⟩
    have Hnm (n m:ℕ) (hn:N≤n) (hm:N≤m) (hle:m≤n):L2norm joint (fun w=>X n w-X m w)<ε:=by
      have H1:=hN n hn; have H2:=hN m hm
      rw [Real.dist_eq] at H1 H2
      change L2norm joint (fun w=>finiteSum a F (range n) w-finiteSum a F (range m) w)<ε
      rw [finiteSum_diff a F hle,(HX (range n\range m)).2.2,scalarSum_diff a κ F hle,integral_sub (hints _) (hints _)]
      exact (Real.sqrt_lt' hε).mpr (by linarith [(abs_lt.mp H1).2,(abs_lt.mp H2).1,show 0<ε^2 by positivity])
    intro n hn m hm
    by_cases h:m≤n
    · exact Hnm n m hn hm h
    · have HE:L2norm joint (fun w=>X n w-X m w)=L2norm joint (fun w=>X m w-X n w):=by unfold L2norm; congr 1; apply integral_congr_ae; exact Eventually.of_forall (fun w=>by change ‖X n w-X m w‖^2=‖X m w-X n w‖^2; rw [norm_sub_rev])
      rw [HE]; exact Hnm m n hm hn (le_of_not_ge h)
  obtain ⟨S,hS⟩:=lf.complete joint X hOK Hcauchy
  refine ⟨S,hS,lf.mean_limit joint hj.1 _ _ hS (fun n=>(HX (range n)).2.1),?_⟩
  have H1:=lf.norm_limit joint X S hS
  have H2:Tendsto (fun n=>L2norm joint (X n)) atTop (𝓝 (Real.sqrt (∫ r,scalarTotal a κ F r ∂μ))):=by
    have H:=Real.continuous_sqrt.continuousAt.tendsto.comp HI
    apply H.congr; intro n; exact (HX (range n)).2.2.symm
  exact tendsto_nhds_unique H1 H2
end SplitLimit

import NormCrosswalk
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset TopologicalSpace
namespace BS
noncomputable section
variable {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [ProperSpace X] [SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X]
/-- For closed-ball hit infinitely often, local compactness produces an
actual subsequential limit inside the ball. -/
theorem frequent_closedBall_cluster (u : ℕ→X) (d : X) (r : ℝ)
    (h : ∀N : ℕ,∃n≥N,u n∈Metric.closedBall d r) :
    (omegaLim u ∩ Metric.closedBall d r).Nonempty := by
  choose g hge hg using h
  have ht : Tendsto g atTop atTop := tendsto_atTop.2 fun N=>
    (eventually_ge_atTop N).mono (fun m hm=>hm.trans (hge m))
  obtain ⟨⟨y,hy⟩,_,hsub⟩ := omega_nonempty_compact (u:=u∘g) (isCompact_closedBall d r) hg
  exact ⟨y,MapClusterPt.of_comp ht hy,hsub hy⟩
theorem cluster_frequent_ball (u : ℕ→X) (y d : X) (r : ℝ)
    (hy : y∈omegaLim u) (hb : y∈Metric.ball d r) :
    ∀N : ℕ,∃n≥N,u n∈Metric.closedBall d r := by
  obtain ⟨g,hg,hlim⟩ := (show MapClusterPt y atTop u from hy).tendsto_subseq
  intro N
  have hN := (tendsto_atTop.1 hg.tendsto_atTop) N
  have hM : ∀ᶠ n in atTop,(u∘g) n∈Metric.ball d r := hlim (Metric.isOpen_ball.mem_nhds hb)
  obtain ⟨k,hk,hkb⟩ := (hN.and hM).exists
  exact ⟨g k,hk,Metric.ball_subset_closedBall hkb⟩

/-- Effros measurability of the actual cluster-limit random set: for each
open U the event of meeting U is measurable. No measurable random
selection or compactness of the entire ambient space is assumed. -/
theorem omega_hit_measurable (u : ℕ→Ω→X) (hu : ∀n,Measurable (u n))
    (U : Set X) (hU : IsOpen U) : MeasurableSet {e | (omegaLim (fun n=>u n e) ∩ U).Nonempty} := by
  classical
  obtain ⟨D,hD,hDense⟩ := exists_countable_dense X
  letI : Countable D := hD.to_subtype
  let C : Set (D×ℚ) := {a | Metric.closedBall (a.1:X) (a.2:ℝ) ⊆ U}
  let H : (D×ℚ)→Set Ω := fun a=> {e | ∀ N : ℕ,∃n≥N,u n e∈Metric.closedBall (a.1:X) (a.2:ℝ)}
  have hH : ∀a,MeasurableSet (H a) := by
    intro a
    have heq : H a=⋂ N : ℕ,⋃ n : ℕ,if N≤n then (u n) ⁻¹' Metric.closedBall (a.1:X) (a.2:ℝ) else ∅ := by
      ext e
      simp only [H,mem_setOf_eq,mem_iInter,mem_iUnion]
      constructor
      · intro hh N
        obtain ⟨n,hn,hm⟩ := hh N
        exact ⟨n,by simp [hn,hm]⟩
      · intro hh N
        obtain ⟨n,hn⟩ := hh N
        by_cases h : N≤n
        · exact ⟨n,h,by simpa [h] using hn⟩
        · simp [h] at hn
    rw [heq]
    apply MeasurableSet.iInter; intro N
    apply MeasurableSet.iUnion; intro n
    split_ifs
    · exact (hu n) Metric.isClosed_closedBall.measurableSet
    · exact MeasurableSet.empty
  have heq : {e | (omegaLim (fun n=>u n e) ∩ U).Nonempty} = ⋃ a : D×ℚ, if a∈C then H a else ∅ := by
    ext e
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨y,hy,hyU⟩
      obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 hU y hyU
      have hB : (Metric.ball y (ε/4) ∩ D).Nonempty :=
        hDense.inter_open_nonempty _ Metric.isOpen_ball ⟨y,Metric.mem_ball_self (by linarith)⟩
      obtain ⟨d,hd,hdD⟩ := hB
      have hdist : dist d y<ε/4 := hd
      obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn (show dist d y<ε-dist d y by linarith)
      have hrU : Metric.closedBall d (r:ℝ) ⊆ U :=
        (Metric.closedBall_subset_ball' (by linarith : (r:ℝ)+dist d y<ε)).trans hball
      have hyB : y∈Metric.ball d (r:ℝ) := by rw [Metric.mem_ball,dist_comm]; exact hr₁
      let a : D×ℚ := (⟨d,hdD⟩,r)
      have ha : a∈C := hrU
      have hh : e∈H a := cluster_frequent_ball (fun n=>u n e) y d r hy hyB
      exact ⟨a,by simp [ha,hh]⟩
    · rintro ⟨a,ha⟩
      by_cases hac : a∈C
      · have hh : e∈H a := by simpa [hac] using ha
        obtain ⟨y,hy,hyb⟩ := frequent_closedBall_cluster (fun n=>u n e) a.1 a.2 hh
        exact ⟨y,hy,hac hyb⟩
      · simp [hac] at ha
  rw [heq]
  apply MeasurableSet.iUnion; intro a
  split_ifs
  · exact hH a
  · exact MeasurableSet.empty
end
end BS

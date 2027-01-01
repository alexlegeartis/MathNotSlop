import Cutoffs
namespace LowerAssouad
open Set MeasureTheory
noncomputable section

theorem coordinate_continuous (i : ℕ) : Continuous (fun x : Ray => x.val i) := by
  apply continuous_def.mpr
  intro U hU
  apply Metric.isOpen_iff.mpr
  intro x hx
  refine ⟨scale i,scale_pos i,?_⟩
  intro y hy
  have h := (dist_lt_scale_iff y x i).mp (Metric.mem_ball.mp hy)
  have H := (prefix_congr y.val x.val (i+1)).mp h i (by omega)
  change y.val i∈U
  change x.val i∈U at hx
  rwa [H]

/-- The metric induces the product subspace topology and its image is closed. -/
theorem ray_product_closed_embedding :
    Topology.IsClosedEmbedding (fun x : Ray => x.val) := by
  apply Continuous.isClosedEmbedding
  · exact continuous_pi coordinate_continuous
  · exact fun _ _ h => Subtype.ext h

theorem ray_product_closed :
    IsClosed {f : ℕ → Digit | ∀ k, valid root (pref f k)} := by
  have h := ray_product_closed_embedding.isClosed_range
  have hEq : Set.range (fun x : Ray => x.val)={f : ℕ → Digit | ∀ k, valid root (pref f k)} := by
    ext f
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro H
      exact ⟨⟨f,H⟩,rfl⟩
  rwa [hEq] at h

/-- The note's explicit component lower count (period n+1). -/
theorem component_explicit_count (n : ℕ) (s : State) (hs : component n s) (L : ℕ) :
    (3:ℝ)^L*(2/3:ℝ)^((L:ℝ)/((n+1:ℕ):ℝ)+1)≤(N s L:ℝ) := by
  let a : ℝ := 2/3
  let m : ℝ := (n+1:ℕ)
  let rate := 3*a^(1/m)
  have ha : 0<a := by norm_num [a]
  have hm : 0<m := by dsimp [m]; positivity
  have hrate : 0<rate := by dsimp [rate]; positivity
  have hrate3 : rate≤3 := by
    dsimp [rate]
    have hh : a^(1/m)≤1 := Real.rpow_le_one (by norm_num [a]) (by norm_num [a]) (by positivity)
    linarith
  have hpow : rate^(n+1)=2*(3:ℝ)^n := by
    dsimp [rate]
    rw [mul_pow,← Real.rpow_mul_natCast ha.le]
    change (3:ℝ)^(n+1)*a^(1/m*m)=_
    rw [show 1/m*m=1 by field_simp,Real.rpow_one,pow_succ]
    dsimp [a]
    ring
  have H := N_component_lower hrate hrate3 hpow.le s hs L
  have he : a*rate^L=(3:ℝ)^L*a^((L:ℝ)/m+1) := by
    dsimp [rate]
    rw [mul_pow,← Real.rpow_mul_natCast ha.le,show 1/m*(L:ℝ)=(L:ℝ)/m by ring,
      Real.rpow_add ha,Real.rpow_one]
    ring
  change a*rate^L≤_ at H
  rw [he] at H
  exact H

/-- The source's approximate-attainment theorem is an external, explicitly
typed hypothesis for this related-work consequence only. It is not used by
either nonattainment proof. Käenmäki--Lehrbäck Theorem 3.2. -/
def ApproxAttainmentF : Prop :=
  ∀ ε>0, ∃ μ : Measure F, ∃ _ : IsFiniteMeasure μ,
    FullSupport μ ∧ regDim μ>lowerDim-ε

def allMeasureValues : Set ℝ :=
  {d | ∃ μ : Measure F, ∃ _ : IsFiniteMeasure μ, FullSupport μ ∧ d=regDim μ}

theorem variational_consequence (known : ApproxAttainmentF) :
    sSup allMeasureValues=sDim := by
  have hx : allMeasureValues.Nonempty := by
    obtain ⟨μ,hm,hs,_⟩ := known 1 (by norm_num)
    exact ⟨regDim μ,μ,hm,hs,rfl⟩
  have hb : BddAbove allMeasureValues := by
    refine ⟨sDim,?_⟩
    rintro d ⟨μ,hm,hs,rfl⟩
    exact (regDim_lt μ hs).le
  apply le_antisymm
  · apply csSup_le hx
    rintro d ⟨μ,hm,hs,rfl⟩
    exact (regDim_lt μ hs).le
  · by_contra h
    have hlt : sSup allMeasureValues<sDim := lt_of_not_ge h
    let ε := (sDim-sSup allMeasureValues)/2
    have hε : 0<ε := by dsimp [ε]; linarith
    obtain ⟨μ,hm,hs,hμ⟩ := known ε hε
    rw [lowerDim_eq] at hμ
    have H := le_csSup hb (show regDim μ∈allMeasureValues from ⟨μ,hm,hs,rfl⟩)
    dsimp [ε] at hμ
    linarith

#print axioms ray_product_closed_embedding
#print axioms component_explicit_count
#print axioms variational_consequence
end
end LowerAssouad

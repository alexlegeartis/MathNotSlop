import IdealTopology
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators
open Filter Set Metric
namespace Beckhoff
noncomputable section
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
theorem avoid_ker_iff {k : ℕ} (p : S B k) (C : Set B) :
    kerS p ∈ avoid C ↔ ∀ x∈C, 0<p.val x := by
  constructor
  · intro h x hx
    apply lt_of_le_of_ne (p.2.1.nonneg x)
    intro he
    exact (Set.disjoint_left.mp h) (kerS_mem p x |>.2 he.symm) hx
  · intro h
    apply Set.disjoint_left.mpr
    intro x h1 h2
    exact (ne_of_gt (h x h2)) ((kerS_mem p x).1 h1)
theorem avoid_openInf {C : Set B} (hC : IsCompact C) : @IsOpen (Id B) (tauInf B) (avoid C) := by
  intro k
  rcases C.eq_empty_or_nonempty with hE | hE
  · simp [hE,avoid]
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hp0 := (avoid_ker_iff p C).1 hp
  obtain ⟨x₀,hx₀,hmin⟩ := hC.exists_isMinOn hE (sp_continuous p).continuousOn
  let m := p.val x₀
  let K := (k:ℝ)+1
  let r := m/(4*K)
  have hm : 0 < m := hp0 x₀ hx₀
  have hK : 0 < K := by unfold K; positivity
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨D,hDC,hD,hcover⟩ := Metric.finite_approx_of_totallyBounded hC.totallyBounded r hr
  let V : Set (S B k) := ⋂ a∈D, {q | m/2<q.val a}
  have hV : IsOpen V := hD.isOpen_biInter fun a _ =>
    isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)
  have hpV : p ∈ V := by
    simp only [V,mem_iInter,mem_setOf_eq]
    intro a ha
    have hh := hmin (hDC ha)
    change m ≤ p.val a at hh
    linarith
  refine Filter.mem_of_superset (hV.mem_nhds hpV) ?_
  intro q hq
  apply (avoid_ker_iff q C).2
  intro x hx
  obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp (hcover hx)
  have hqa : m/2 < q.val a := by
    have h : ∀ a∈D, m/2<q.val a := by simpa only [V,mem_iInter,mem_setOf_eq] using hq
    exact h a ha
  have hdist : ‖x-a‖ < r := by simpa [Metric.mem_ball,dist_eq_norm] using hxa
  have hlip := sp_lipschitz_bound q x a
  change |q.val x-q.val a| ≤ K*‖x-a‖ at hlip
  have hmul := mul_lt_mul_of_pos_left hdist hK
  have heq : K*r=m/4 := by dsimp [r]; field_simp
  have hneg := neg_le_abs (q.val x-q.val a)
  linarith only [hm,hqa,hlip,hmul,heq,hneg]
theorem tauC_openInf (U : Set (Id B)) (hU : @IsOpen (Id B) (tauC B) U) :
    @IsOpen (Id B) (tauInf B) U := by
  letI : TopologicalSpace (Id B) := tauInf B
  apply isOpen_iff_mem_nhds.mpr
  intro I hI
  obtain ⟨C,hC,hIC,hsub⟩ := hU I hI
  exact Filter.mem_of_superset ((avoid_openInf hC).mem_nhds hIC) hsub
theorem avoid_singleton_separates (I J : Id B) (x : B)
    (hx : x∈J.val) (hn : x∉I.val) :
    I ∈ avoid ({x}:Set B) ∧ J ∉ avoid ({x}:Set B) := by
  exact ⟨Set.disjoint_singleton_right.mpr hn,fun h => (Set.disjoint_singleton_right.mp h) hx⟩
end
end Beckhoff

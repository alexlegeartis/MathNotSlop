import Four
open scoped ENNReal BigOperators
open Set MeasureTheory Function
namespace CoverHart
noncomputable section

/-- Ordinary (point-separating) metric, as a real-valued loss. -/
def MetricLoss {X : Type*} (L : Loss X) : Prop :=
  Nonneg L ∧ DiagonalZero L ∧ SymmetricLoss L ∧
  (∀a b c,L a c≤L a b+L b c) ∧ ∀a b,L a b=0→a=b

/-- Exactly the two families from the source: separately measurable
metrics and nonnegative continuous negative definite kernels. -/
def Generator {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (L : Loss X) : Prop :=
  (MetricLoss L∧SeparateMeasurable L)∨(NegDef L∧Continuous (fun x : X×X=>L x.1 x.2))

/-- The algebraic convex cone of finite nonnegative combinations. -/
def GeneratedCone {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (L : Loss X) : Prop :=
  ∃n : ℕ,∃G : Fin n→Loss X,∃c : Fin n→ℝ,
    (∀i,0≤c i) ∧ (∀i,Generator (G i)) ∧ ∀a b,L a b=∑i,c i*G i a b

theorem single_generator {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {L : Loss X}
    (h : Generator L) : GeneratedCone L := by
  refine ⟨1,fun _=>L,fun _=>1,fun _=>zero_le_one,fun _=>h,?_⟩
  intro a b; simp

theorem generator_nonneg {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {L : Loss X}
    (h : Generator L) : Nonneg L := by
  rcases h with h|h
  · exact h.1.1
  · exact h.1.1

theorem cone_nonneg {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {L : Loss X}
    (h : GeneratedCone L) : Nonneg L := by
  obtain ⟨n,G,c,hc,hG,hL⟩ := h
  intro a b; rw [hL]
  exact Finset.sum_nonneg fun i _=>mul_nonneg (hc i) (generator_nonneg (hG i) a b)

theorem finite_negDef_generator {X : Type*} [Finite X] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] {L : Loss X} (h : NegDef L) : Generator L :=
  Or.inr ⟨h,continuous_of_discreteTopology⟩

/-- A single *linear* separating inequality for both generating families.
No averaging of decompositions and no closure assumption are required. -/
def separator (L : Loss (Fin 4)) : ℝ :=
  L 0 1+L 2 3-(L 0 2+L 0 3+L 1 2+L 1 3)

theorem metric_separator {L : Loss (Fin 4)} (h : MetricLoss L) : separator L≤0 := by
  have hs := h.2.2.1
  have ht := h.2.2.2.1
  have h1 := ht 0 2 1
  have h2 := ht 0 3 1
  have h3 := ht 2 0 3
  have h4 := ht 2 1 3
  rw [hs 2 1] at h1
  rw [hs 3 1] at h2
  rw [hs 2 0] at h3
  rw [hs 2 1] at h4
  unfold separator
  linarith

theorem contrast_quad_generic (L : Loss (Fin 4)) (hd : DiagonalZero L) (hs : SymmetricLoss L) :
    quad L contrast=2*separator L := by
  unfold quad mean separator
  simp_rw [sum_four]
  simp (disch := decide) [contrast,hd 0,hd 1,hd 2,hd 3,hs 1 0,hs 2 0,hs 2 1,hs 3 0,hs 3 1,hs 3 2]
  ring

theorem negDef_separator {L : Loss (Fin 4)} (h : NegDef L) : separator L≤0 := by
  have H := (direct_of_negDef h).2.2.2 contrast contrast_sum
  rw [contrast_quad_generic L h.2.1 h.2.2.1] at H
  linarith

theorem generator_separator {L : Loss (Fin 4)} (h : Generator L) : separator L≤0 := by
  rcases h with h|h
  · exact metric_separator h.1
  · exact negDef_separator h.1

theorem separator_sum {n : ℕ} (G : Fin n→Loss (Fin 4)) (c : Fin n→ℝ)
    (L : Loss (Fin 4)) (h : ∀a b,L a b=∑i,c i*G i a b) :
    separator L=∑i,c i*separator (G i) := by
  unfold separator
  simp only [h,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem cone_separator {L : Loss (Fin 4)} (h : GeneratedCone L) : separator L≤0 := by
  obtain ⟨n,G,c,hc,hG,hL⟩ := h
  rw [separator_sum G c L hL]
  exact Finset.sum_nonpos (fun i _=>mul_nonpos_of_nonneg_of_nonpos (hc i) (generator_separator (hG i)))

theorem separator_special (r : ℝ) : separator (special r)=r-3 := by
  simp (disch := decide) [separator,special]
  ring

theorem four_cone_iff (r : ℝ) : GeneratedCone (special r) ↔ 0≤r ∧ r≤3 := by
  constructor
  · intro h
    have H:=cone_separator h
    rw [separator_special] at H
    exact ⟨by simpa only [special_edge] using cone_nonneg h 0 1,by linarith⟩
  · intro h
    exact single_generator (finite_negDef_generator ((four_CND_iff r).2 h))

theorem continuous_separator : Continuous separator := by
  have h (i j : Fin 4) : Continuous (fun L : Loss (Fin 4)=>L i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact ((h 0 1).add (h 2 3)).sub ((((h 0 2).add (h 0 3)).add (h 1 2)).add (h 1 3))

theorem closure_cone_separator {L : Loss (Fin 4)} (h : L∈closure {L | GeneratedCone L}) :
    separator L≤0 :=
  (closure_minimal (fun _ hx=>cone_separator hx) (isClosed_le continuous_separator continuous_const)) h

theorem closure_cone_nonneg {L : Loss (Fin 4)} (h : L∈closure {L | GeneratedCone L}) (a b : Fin 4) :
    0≤L a b := by
  have hc : Continuous (fun L : Loss (Fin 4)=>L a b) := (continuous_apply b).comp (continuous_apply a)
  exact (closure_minimal (fun _ hx=>cone_nonneg hx a b) (isClosed_le continuous_const hc)) h

theorem four_closed_cone_iff (r : ℝ) : special r∈closure {L | GeneratedCone L}↔0≤r∧r≤3 := by
  constructor
  · intro h
    have H:=closure_cone_separator h
    rw [separator_special] at H
    exact ⟨by simpa only [special_edge] using closure_cone_nonneg h 0 1,by linarith⟩
  · intro h; exact subset_closure ((four_cone_iff r).2 h)

end
end CoverHart

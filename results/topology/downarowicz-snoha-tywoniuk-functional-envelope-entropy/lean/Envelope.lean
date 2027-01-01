import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Set Filter Function
open scoped Topology
namespace DST
noncomputable section

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]

/-- The actual uniform functional envelope: left composition on the
space of continuous maps, with mathlib's compact-domain sup metric. -/
def envelope (T : C(X,X)) (f : C(X,X)) : C(X,X) := T.comp f
@[simp] lemma envelope_apply (T f : C(X,X)) (x : X) :
    envelope T f x=T (f x) := rfl
@[simp] lemma iterate_envelope (T f : C(X,X)) (n : ℕ) (x : X) :
    (envelope T)^[n] f x=(T : X→X)^[n] (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',envelope_apply,ih]

lemma envelope_uniform (T : C(X,X)) : UniformContinuous (envelope T) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous T.continuous) ε hε
  refine ⟨δ,hδ,fun f g hfg=>?_⟩
  apply ContinuousMap.dist_lt_of_nonempty
  intro x
  exact H ((ContinuousMap.dist_apply_le_dist x).trans_lt hfg)

/-- Uniform equicontinuity of the forward iterates. On compact X it
coincides with the usual equicontinuity of that family. -/
def UEq (T : X→X) : Prop :=
  ∀ ε>0, ∃ δ>0, ∀ a b, dist a b<δ → ∀ j : ℕ,dist (T^[j] a) (T^[j] b)<ε

lemma UEq_iff (T : X→X) : UEq T ↔ UniformEquicontinuous (fun j : ℕ => T^[j]) := by
  rw [Metric.uniformity_basis_dist.uniformEquicontinuous_iff Metric.uniformity_basis_dist]
  rfl

lemma UEq_equicont (T : X→X) : UEq T ↔ Equicontinuous (fun j : ℕ=>T^[j]) := by
  rw [UEq_iff]
  exact ⟨UniformEquicontinuous.equicontinuous,CompactSpace.uniformEquicontinuous_of_equicontinuous⟩

lemma envelope_eqc (T : C(X,X)) (h : UEq (T : X→X)) : UEq (envelope T) := by
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := h (ε/2) (by linarith)
  refine ⟨δ,hδ,?_⟩
  intro f g hfg j
  apply ContinuousMap.dist_lt_of_nonempty
  intro x
  rw [iterate_envelope,iterate_envelope]
  exact (H (f x) (g x) ((ContinuousMap.dist_apply_le_dist x).trans_lt hfg) j).trans (by linarith)

/-- A finite initial segment of the iterates has a uniform modulus. -/
lemma finite_initial_uniform (T : C(X,X)) (ε : ℝ) (hε : 0<ε) (N : ℕ) :
    ∃ δ>0, ∀ a b : X,dist a b<δ → ∀ j<N,dist ((T : X→X)^[j] a) ((T : X→X)^[j] b)<ε := by
  induction N with
  | zero => exact ⟨1,by norm_num,by simp⟩
  | succ N ih =>
    obtain ⟨δ,hδ,H⟩ := ih
    obtain ⟨η,hη,J⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (T.continuous.iterate N)) ε hε
    refine ⟨min δ η,lt_min hδ hη,?_⟩
    intro a b hab j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
    · exact H a b (hab.trans_le (min_le_left _ _)) j hj
    · exact J (hab.trans_le (min_le_right _ _))

#print axioms envelope_uniform
#print axioms UEq_iff
#print axioms envelope_eqc
end
end DST

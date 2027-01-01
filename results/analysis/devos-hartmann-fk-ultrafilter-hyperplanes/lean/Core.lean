import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.Star
import Mathlib.Tactic.NormNum
open Filter Set Metric Topology
namespace FKHyper
noncomputable section

abbrev Bounded := BoundedContinuousFunction ℕ ℂ

def block (i : ℕ) : Set ℕ := {n | n.unpair.1=i}

def U (i : ℕ) : Ultrafilter ℕ := (Filter.hyperfilter ℕ).map (Nat.pair i)

lemma U_block (i : ℕ) : block i ∈ U i := by
  rw [U,Ultrafilter.mem_map]
  have H : (Nat.pair i) ⁻¹' block i = univ := by ext n; simp [block]
  rw [H]
  exact Ultrafilter.mem_coe.mp Filter.univ_mem

lemma U_atTop (i : ℕ) : (U i : Filter ℕ) ≤ atTop := by
  change Tendsto (Nat.pair i) ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) atTop
  exact (tendsto_atTop_mono (Nat.right_le_pair i) tendsto_id).mono_left Nat.hyperfilter_le_atTop

/-- The compact closed ball containing the sequence supplies an actual
ultralimit even though the entire scalar field is not compact. -/
lemma limit_exists (u : Ultrafilter ℕ) (f : Bounded) :
    ∃ z ∈ closedBall (0:ℂ) ‖f‖, Tendsto f (u : Filter ℕ) (𝓝 z) := by
  have H : closedBall (0:ℂ) ‖f‖ ∈ u.map f := by
    rw [Ultrafilter.mem_map]
    have he : f ⁻¹' closedBall (0:ℂ) ‖f‖ = univ := by
      ext n
      simp only [mem_preimage,mem_closedBall,dist_zero_right,mem_univ,iff_true]
      exact f.norm_coe_le_norm n
    rw [he]
    exact Ultrafilter.mem_coe.mp Filter.univ_mem
  exact (isCompact_closedBall (0:ℂ) ‖f‖).ultrafilter_le_nhds' (u.map f) H

def chi (u : Ultrafilter ℕ) (f : Bounded) : ℂ := Classical.choose (limit_exists u f)

lemma chi_tendsto (u : Ultrafilter ℕ) (f : Bounded) : Tendsto f (u : Filter ℕ) (𝓝 (chi u f)) :=
  (Classical.choose_spec (limit_exists u f)).2

lemma chi_bound (u : Ultrafilter ℕ) (f : Bounded) : ‖chi u f‖≤‖f‖ := by
  have H := (Classical.choose_spec (limit_exists u f)).1
  simpa only [chi,mem_closedBall,dist_zero_right] using H

lemma chi_unique (u : Ultrafilter ℕ) (f : Bounded) (z : ℂ) (h : Tendsto f (u : Filter ℕ) (𝓝 z)) : chi u f=z :=
  tendsto_nhds_unique (chi_tendsto u f) h

lemma chi_const (u : Ultrafilter ℕ) (z : ℂ) : chi u (BoundedContinuousFunction.const ℕ z)=z := by
  apply chi_unique
  exact tendsto_const_nhds

lemma chi_add (u : Ultrafilter ℕ) (f g : Bounded) : chi u (f+g)=chi u f+chi u g := by
  apply chi_unique
  exact (chi_tendsto u f).add (chi_tendsto u g)

lemma chi_mul (u : Ultrafilter ℕ) (f g : Bounded) : chi u (f*g)=chi u f*chi u g := by
  apply chi_unique
  exact (chi_tendsto u f).mul (chi_tendsto u g)

lemma chi_smul (u : Ultrafilter ℕ) (z : ℂ) (f : Bounded) : chi u (z•f)=z*chi u f := by
  apply chi_unique
  exact tendsto_const_nhds.mul (chi_tendsto u f)

lemma chi_star (u : Ultrafilter ℕ) (f : Bounded) : chi u (star f)=star (chi u f) := by
  apply chi_unique
  exact (chi_tendsto u f).star

lemma chi_convergent (i : ℕ) (f : Bounded) (z : ℂ) (h : Tendsto f atTop (𝓝 z)) : chi (U i) f=z :=
  chi_unique _ _ _ (h.mono_left (U_atTop i))

end
end FKHyper

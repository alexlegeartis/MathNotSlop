import Characters
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
open Filter Set Metric Topology
namespace FKHyper
noncomputable section

abbrev PairIndex := {p : ℕ×ℕ // p.1<p.2}
def family (p : PairIndex) : Submodule ℂ Bounded := hyper p.val.1 p.val.2

def correction (f : Bounded) (i j : ℕ) : Bounded := f+(character j f-character i f)•indicator i

lemma correction_mem (f : Bounded) {i j : ℕ} (hij : i≠j) : correction f i j∈hyper i j := by
  change gap i j (correction f i j)=0
  rw [correction,map_add,map_smul,gap_indicator i j hij,smul_eq_mul,mul_one]
  change character i f-character j f+(character j f-character i f)=0
  ring

lemma correction_dist (f : Bounded) (i j : ℕ) :
    dist (correction f i j) f ≤ dist (character j f) (character i f) := by
  rw [dist_eq_norm,dist_eq_norm,correction]
  have he : f+(character j f-character i f)•indicator i-f=(character j f-character i f)•indicator i := by abel
  rw [he,norm_smul]
  exact (mul_le_mul_of_nonneg_left (indicator_norm i) (norm_nonneg _)).trans_eq (mul_one _)

lemma close_chars (f : Bounded) {ε : ℝ} (hε : 0<ε) :
    ∃ i j : ℕ, i<j ∧ dist (character j f) (character i f)<ε := by
  have H (i : ℕ) : character i f ∈ closedBall (0:ℂ) ‖f‖ := by
    rw [mem_closedBall,dist_zero_right,character_apply]
    exact chi_bound _ f
  obtain ⟨z,hz,φ,hφ,hconv⟩ := (isCompact_closedBall (0:ℂ) ‖f‖).tendsto_subseq H
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hconv (ε/2) (by linarith)
  refine ⟨φ N,φ (N+1),hφ (Nat.lt_succ_self N),?_⟩
  have h1 := hN N le_rfl
  have h2 := hN (N+1) (Nat.le_succ N)
  change dist (character (φ N) f) z<ε/2 at h1
  change dist (character (φ (N+1)) f) z<ε/2 at h2
  have h3 := dist_triangle (character (φ (N+1)) f) z (character (φ N) f)
  rw [dist_comm z] at h3
  linarith

theorem union_dense : Dense (⋃ p : PairIndex, (family p : Set Bounded)) := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨i,j,hij,hclose⟩ := close_chars x hε
  let p : PairIndex := ⟨(i,j),hij⟩
  refine ⟨correction x i j,?_,?_⟩
  · exact (correction_dist x i j).trans_lt hclose
  · apply mem_iUnion.mpr
    exact ⟨p,correction_mem x hij.ne⟩

theorem family_properties :
    (∀ p : PairIndex, family p≠⊤ ∧ IsClosed (family p:Set Bounded) ∧
      (∀ f z, Tendsto (f:Bounded) atTop (𝓝 (z:ℂ)) → f∈family p)) ∧
      Dense (⋃ p : PairIndex, (family p:Set Bounded)) := by
  refine ⟨?_,union_dense⟩
  intro p
  exact ⟨hyper_proper _ _ p.property.ne,hyper_closed _ _,fun f z h => hyper_convergent _ _ f z h⟩

end
end FKHyper

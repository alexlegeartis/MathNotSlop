import Asymptotic
namespace PoweredCatalan
open Filter Topology
noncomputable section
/-- Literal vincular pattern 23--1--4: the first two positions are adjacent. -/
def OccOther {n:ℕ} (π:Equiv.Perm (Fin n)) : Prop :=
  ∃ i i' j k:Fin n, i.val+1=i'.val ∧ i'<j ∧ j<k ∧ π j<π i ∧ π i<π i' ∧ π i'<π k
def otherCount (n:ℕ) : ℕ := by
  classical
  exact Fintype.card {π:Equiv.Perm (Fin n) // ¬OccOther π}
/-- Beaton–Britt (2026), Theorem 1.5 and Lemma 1.2, exact Wilf-equivalence
stated explicitly in §1 on p.1. -/
def BBInput : Prop := ∀ n:ℕ, otherCount n=avoidCount n
theorem other_asymptotic (H:ParisInput) (J:StirlingInput) (K:CallanInput) (L:BBInput) :
    Tendsto (fun n:ℕ=>(otherCount n:ℝ)/normalizer n) atTop (𝓝 1) := by
  refine (powered_asymptotic H J K).congr' (Eventually.of_forall fun n=>?_ )
  change (avoidCount n:ℝ)/normalizer n=(otherCount n:ℝ)/normalizer n
  rw [L n]
end
end PoweredCatalan

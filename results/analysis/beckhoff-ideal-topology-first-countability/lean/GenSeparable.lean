import JetClosure
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set TopologicalSpace
namespace Beckhoff
noncomputable section
/- Countably many finite-expression levels of an algebra over the separable
field ℂ. This proves separability without relying on any separate C(K) theorem. -/
variable {D : Type} [NormedRing D] [NormedAlgebra ℂ D]
def level (S : Set D) : ℕ→Set D
  | 0 => S ∪ range (algebraMap ℂ D)
  | n+1 => level S n ∪ ((fun z : D×D => z.1+z.2) '' (level S n ×ˢ level S n)) ∪
      ((fun z : D×D => z.1*z.2) '' (level S n ×ˢ level S n))
theorem level_step (S : Set D) (n : ℕ) : level S n⊆level S (n+1) :=
  fun _ h => Or.inl (Or.inl h)
theorem level_mono (S : Set D) : Monotone (level S) := monotone_nat_of_le_succ (level_step S)
theorem level_sep {S : Set D} (hS : IsSeparable S) (n : ℕ) : IsSeparable (level S n) := by
  induction n with
  | zero =>
    exact hS.union (isSeparable_range (continuous_algebraMap ℂ D))
  | succ n ih =>
    exact (ih.union ((ih.prod ih).image continuous_add)).union ((ih.prod ih).image continuous_mul)
theorem adjoin_le_levels (S : Set D) :
    (Algebra.adjoin ℂ S : Set D) ⊆ ⋃ n, level S n := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact mem_iUnion.mpr ⟨0,Or.inl hx⟩
  | algebraMap c => exact mem_iUnion.mpr ⟨0,Or.inr (mem_range_self c)⟩
  | add x y hx hy hx' hy' =>
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx'
    obtain ⟨m,hm⟩ := mem_iUnion.mp hy'
    have hnx := level_mono S (le_max_left n m) hn
    have hmy := level_mono S (le_max_right n m) hm
    exact mem_iUnion.mpr ⟨max n m+1,Or.inl (Or.inr ⟨(x,y),⟨hnx,hmy⟩,rfl⟩)⟩
  | mul x y hx hy hx' hy' =>
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx'
    obtain ⟨m,hm⟩ := mem_iUnion.mp hy'
    have hnx := level_mono S (le_max_left n m) hn
    have hmy := level_mono S (le_max_right n m) hm
    exact mem_iUnion.mpr ⟨max n m+1,Or.inr ⟨(x,y),⟨hnx,hmy⟩,rfl⟩⟩
theorem adjoin_separable {S : Set D} (hS : IsSeparable S) :
    IsSeparable (Algebra.adjoin ℂ S : Set D) :=
  (IsSeparable.iUnion (level_sep hS)).mono (adjoin_le_levels S)
theorem closure_adjoin_separable {S : Set D} (hS : IsSeparable S) :
    SeparableSpace (Algebra.adjoin ℂ S).topologicalClosure :=
  (adjoin_separable hS).closure.separableSpace
end
end Beckhoff

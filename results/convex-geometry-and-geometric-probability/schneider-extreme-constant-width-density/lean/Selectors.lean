import Model
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.Abel
open Set Metric
namespace SelectorAux
variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
def family (s : I → I) (u : I → E) (e : I) (p : E) (C : Set (I → E)) :=
  {f : I → E | f ∈ C ∧ f e = p ∧ (∀ i, f i - f (s i) = u i) ∧
    ∀ i j, ‖f i - f j‖ ≤ 1}

theorem compact (s : I → I) (u : I → E) (e : I) (p : E)
    {C : Set (I → E)} (h : IsClosed C) : IsCompact (family s u e p C) := by
  refine (isCompact_univ_pi (fun _ : I => isCompact_closedBall p 1)).of_isClosed_subset ?_ ?_
  · unfold family
    simp only [setOf_and, setOf_forall]
    exact h.inter ((isClosed_eq (continuous_apply e) continuous_const).inter
      ((isClosed_iInter fun i => isClosed_eq ((continuous_apply i).sub
        (continuous_apply (s i))) continuous_const).inter
       (isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le ((continuous_apply i).sub (continuous_apply j)).norm continuous_const)))
  · intro f hf i _
    rw [mem_closedBall, dist_eq_norm, ← hf.2.1]
    exact hf.2.2.2 i e

theorem convex (s : I → I) (u : I → E) (e : I) (p : E)
    {C : Set (I → E)} (h : Convex ℝ C) : Convex ℝ (family s u e p C) := by
  intro f hf g hg a b ha hb hab
  have comb (x : E) : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
  have diff (i j : I) :
      (a • f + b • g) i - (a • f + b • g) j =
      a • (f i - f j) + b • (g i - g j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_sub]
    abel
  refine ⟨h hf.1 hg.1 ha hb hab, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, hf.2.1, hg.2.1, comb]
  · intro i
    rw [diff, hf.2.2.1 i, hg.2.2.1 i, comb]
  · intro i j
    rw [diff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    simpa only [mul_one, hab] using add_le_add
      (mul_le_mul_of_nonneg_left (hf.2.2.2 i j) ha)
      (mul_le_mul_of_nonneg_left (hg.2.2.2 i j) hb)
end SelectorAux

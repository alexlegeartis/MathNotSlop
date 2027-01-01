import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Logic.Equiv.Nat
open scoped ENNReal
noncomputable section
namespace SplitSeq
abbrev E (p : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) p
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
lemma bound (hp : 0 < p.toReal) (e : ℕ ↪ ℕ) (x : E p) (s : Finset ℕ) :
    ∑ i ∈ s, ‖x (e i)‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal := by
  simpa only [Finset.sum_map] using lp.sum_rpow_le_norm_rpow hp x (s.map e)
def part (hp : 0 < p.toReal) (e : ℕ ↪ ℕ) : E p →L[ℝ] E p :=
  LinearMap.mkContinuous
    ({ toFun := fun x => ⟨fun i => x (e i), memℓp_gen' (bound hp e x)⟩
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : E p →ₗ[ℝ] E p)
    1 (by
      intro x
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le hp (norm_nonneg x) (bound hp e x))
end SplitSeq

open SplitSeq in
def lpProdEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpTop : p ≠ ∞) :
    (E p × E p) ≃L[ℝ] E p := by
  have hp := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le (show 1 ≤ p from Fact.out))) hpTop
  let e := Equiv.natSumNatEquivNat
  let l : ℕ ↪ ℕ := ⟨fun i => e (.inl i), fun _ _ h => Sum.inl.inj (e.injective h)⟩
  let r : ℕ ↪ ℕ := ⟨fun i => e (.inr i), fun _ _ h => Sum.inr.inj (e.injective h)⟩
  let f := (part hp l).prod (part hp r)
  apply ContinuousLinearEquiv.symm
  refine ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.mpr ?_) (LinearMap.range_eq_top.mpr ?_)
  · intro x y h
    change f x = f y at h
    apply lp.ext
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    cases i with
    | inl a => exact congrArg (fun z : E p × E p => z.1 a) h
    | inr a => exact congrArg (fun z : E p × E p => z.2 a) h
  · rintro ⟨x,y⟩
    let g : ℕ → ℝ := fun i => Sum.elim (fun a => x a) (fun a => y a) (e.symm i)
    have hg : Memℓp g p := by
      apply memℓp_gen' (C := ‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal)
      intro s
      let t := s.map e.symm.toEmbedding
      have h := add_le_add (lp.sum_rpow_le_norm_rpow hp x t.toLeft)
        (lp.sum_rpow_le_norm_rpow hp y t.toRight)
      have ht := Finset.sum_sum_eq_sum_toLeft_add_sum_toRight t
        (fun i => ‖Sum.elim (fun a => x a) (fun a => y a) i‖ ^ p.toReal)
      have aux := le_trans ht.le h
      simpa only [t, Finset.sum_map, Equiv.toEmbedding_apply, g] using aux
    refine ⟨⟨g,hg⟩, ?_⟩
    change f ⟨g,hg⟩ = (x,y)
    apply Prod.ext
    · apply lp.ext
      funext a
      change g (e (.inl a)) = x a
      simp [g]
    · apply lp.ext
      funext a
      change g (e (.inr a)) = y a
      simp [g]
#print axioms lpProdEquiv

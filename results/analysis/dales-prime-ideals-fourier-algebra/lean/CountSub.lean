import Mathlib.Logic.Equiv.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Countable
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic
namespace Dales
theorem count_sub (Γ : Type*) [AddCommGroup Γ] [Infinite Γ] :
    ∃ H : AddSubgroup Γ, Countable H ∧ Infinite H := by
  let e := Infinite.natEmbedding Γ
  let f : List ℕ → Γ := fun l => (l.map e).sum
  let g : List ℕ × List ℕ → Γ := fun p => f p.1 - f p.2
  let H : AddSubgroup Γ := {
    carrier := Set.range g
    zero_mem' := ⟨([],[]),sub_self _⟩
    add_mem' := by
      rintro _ _ ⟨⟨a,b⟩,rfl⟩ ⟨⟨c,d⟩,rfl⟩
      refine ⟨(a++c,b++d),?_⟩
      simp only [g,f,List.map_append,List.sum_append]
      abel
    neg_mem' := by
      rintro _ ⟨⟨a,b⟩,rfl⟩
      exact ⟨(b,a), (neg_sub (f a) (f b)).symm⟩ }
  let j : ℕ → H := fun n => ⟨e n, ⟨([n],[]), by simp [g,f]⟩⟩
  have hj : Function.Injective j := fun i k h => e.injective (congrArg Subtype.val h)
  exact ⟨H,(Set.countable_range g).to_subtype, Infinite.of_injective j hj⟩
end Dales

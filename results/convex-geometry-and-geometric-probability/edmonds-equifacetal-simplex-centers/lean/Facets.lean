import GeometryBase
import Extend
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
namespace Edmonds
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def degD (v : I → V) (i : I) := ∑ j, dist (v i) (v j)
def facetD (v : I → V) (i : I) :=
  ∑ x : {x // x ≠ i}, ∑ y : {y // y ≠ i}, dist (v x) (v y)
lemma deleteD (v : I → V) (i : I) : (∑ j, degD v j) = 2 * degD v i + facetD v i := by
  have h : (∑ x : {x // x ≠ i}, dist (v x) (v i)) = degD v i := by
    unfold degD
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun j => dist (v i) (v j)) i,dist_self,zero_add]
    exact Finset.sum_congr rfl fun x _ => dist_comm _ _
  rw [Fintype.sum_eq_add_sum_subtype_ne (degD v) i]
  have row (x : {x // x ≠ i}) : degD v x = dist (v x) (v i) +
      ∑ y : {y // y ≠ i}, dist (v x) (v y) :=
    Fintype.sum_eq_add_sum_subtype_ne _ i
  simp_rw [row]
  rw [Finset.sum_add_distrib,h]
  unfold facetD
  ring
lemma deg_uniform {v : I → V} (h : Equifacetal v) (i j : I) : degD v i = degD v j := by
  obtain ⟨e,he⟩ := h i j
  have hh : facetD v i = facetD v j :=
    Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b => (he a b).symm
  linarith [deleteD v i,deleteD v j]
theorem equi_iff_trans (v : I → V) : Equifacetal v ↔ Transitive v := by
  constructor
  · intro h i j
    obtain ⟨e,he⟩ := h i j
    have cross (a : {x // x ≠ i}) : dist (v (e a)) (v j) = dist (v a) (v i) := by
      have hh := deg_uniform h (e a) a
      unfold degD at hh
      rw [Fintype.sum_eq_add_sum_subtype_ne (fun b => dist (v (e a)) (v b)) j,
          Fintype.sum_eq_add_sum_subtype_ne (fun b => dist (v a) (v b)) i] at hh
      have hr : (∑ b : {x // x ≠ i}, dist (v a) (v b)) =
          ∑ b : {x // x ≠ j}, dist (v (e a)) (v b) :=
        Fintype.sum_equiv e _ _ fun b => (he a b).symm
      rw [hr] at hh
      exact add_right_cancel hh
    let σ := (Equiv.optionSubtypeNe i).symm.trans ((Equiv.optionCongr e).trans (Equiv.optionSubtypeNe j))
    have si : σ i = j := by simp [σ,Equiv.optionSubtypeNe_symm_self]
    have sa (a : I) (ha : a ≠ i) : σ a = (e ⟨a,ha⟩).val := by
      simp [σ,Equiv.optionSubtypeNe_symm_of_ne ha]
    refine ⟨σ,si,?_⟩
    intro a b
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b; simp
      rw [si,sa b hb,dist_comm,dist_comm (v i)]
      exact cross ⟨b,hb⟩
    by_cases hb : b = i
    · subst b; rw [si,sa a ha]; exact cross ⟨a,ha⟩
    rw [sa a ha,sa b hb]
    exact he ⟨a,ha⟩ ⟨b,hb⟩
  · intro h i j
    obtain ⟨σ,rfl,hσ⟩ := h i j
    exact ⟨σ.subtypeEquiv (fun a => not_congr σ.injective.eq_iff.symm),fun a b => hσ a b⟩
theorem facet_ambient [FiniteDimensional ℝ V] {v : I → V} (h : Equifacetal v) (i j : I) :
    ∃ e : {a // a ≠ i} ≃ {a // a ≠ j}, ∃ f : V ≃ᵃⁱ[ℝ] V, ∀ a : {a : I // a ≠ i}, f (v a) = v (e a) := by
  obtain ⟨e,he⟩ := h i j
  exact ⟨e,extendDistances (fun a => v a.val) (fun a => v (e a)) he⟩
end
end Edmonds

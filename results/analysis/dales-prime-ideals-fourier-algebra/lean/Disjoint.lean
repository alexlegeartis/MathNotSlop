import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic
namespace Dales
theorem shifts {Γ : Type*} [AddCommGroup Γ] [Infinite Γ] (F : ℕ → Finset Γ) :
    ∃ c : ℕ → Γ, ∀ i j : ℕ, i < j → ∀ x ∈ F i, ∀ y ∈ F j, c i + x ≠ c j + y := by
  classical
  have step (n : ℕ) (u : ℕ → Γ) :
      ∃ z : Γ, ∀ i < n, ∀ x ∈ F i, ∀ y ∈ F n, u i + x ≠ z + y := by
    let bad := (Finset.range n).biUnion fun i =>
      (F i).biUnion fun x => (F n).image (fun y => u i + x - y)
    obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset bad
    refine ⟨z, ?_⟩
    intro i hi x hx y hy he
    apply hz
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,
      Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨y,hy,sub_eq_iff_eq_add.mpr he⟩⟩⟩
  let c : ℕ → Γ := Nat.strongRec fun n prev =>
    (step n (fun i => if h : i < n then prev i h else 0)).choose
  refine ⟨c, ?_⟩
  intro i j hij x hx y hy
  have hh := (step j (fun l => if h : l < j then c l else 0)).choose_spec i hij x hx y hy
  rw [dif_pos hij] at hh
  have ce : c j = (step j (fun l => if h : l < j then c l else 0)).choose := by
    unfold c
    rw [Nat.strongRec_eq]
  rw [ce]
  exact hh
end Dales

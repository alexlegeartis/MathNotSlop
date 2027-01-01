import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.List
open Set
noncomputable section
namespace Stevic
namespace Putnam

def stage (A : ℝ) : ℕ→Set ℝ
  | 0 => {0,1,A}
  | n+1 =>
      stage A n ∪ ((fun t : ℝ×ℝ=>t.1+t.2) '' (stage A n ×ˢ stage A n)) ∪
        ((fun t : ℝ×ℝ=>t.1*t.2) '' (stage A n ×ˢ stage A n)) ∪
        ((fun t : ℝ=>-t) '' stage A n) ∪ ((fun t : ℝ=>t⁻¹) '' stage A n)

theorem stage_mono (A : ℝ) : Monotone (stage A) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  simp only [stage,mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl hx)))

theorem stage_count (A : ℝ) (n : ℕ) : (stage A n).Countable := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
      simp only [stage]
      exact ((((ih.union ((ih.prod ih).image _)).union ((ih.prod ih).image _)).union (ih.image _)).union (ih.image _))

def carrier (A : ℝ) := ⋃ n, stage A n

theorem mem_carrier {A x : ℝ} : x∈carrier A ↔ ∃ n, x∈stage A n := by simp [carrier]

def countField (A : ℝ) : Subfield ℝ where
  carrier := carrier A
  zero_mem' := mem_carrier.mpr ⟨0,by simp [stage]⟩
  one_mem' := mem_carrier.mpr ⟨0,by simp [stage]⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨m,hm⟩ := mem_carrier.mp hx
    obtain ⟨n,hn⟩ := mem_carrier.mp hy
    let k := max m n
    have Hx := stage_mono A (le_max_left m n) hm
    have Hy := stage_mono A (le_max_right m n) hn
    refine mem_carrier.mpr ⟨k+1,?_⟩
    simp only [stage,mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(x,y),⟨Hx,Hy⟩,rfl⟩)))
  mul_mem' := by
    intro x y hx hy
    obtain ⟨m,hm⟩ := mem_carrier.mp hx
    obtain ⟨n,hn⟩ := mem_carrier.mp hy
    let k := max m n
    have Hx := stage_mono A (le_max_left m n) hm
    have Hy := stage_mono A (le_max_right m n) hn
    refine mem_carrier.mpr ⟨k+1,?_⟩
    simp only [stage,mem_union]
    exact Or.inl (Or.inl (Or.inr ⟨(x,y),⟨Hx,Hy⟩,rfl⟩))
  neg_mem' := by
    intro x hx
    obtain ⟨m,hm⟩ := mem_carrier.mp hx
    refine mem_carrier.mpr ⟨m+1,?_⟩
    simp only [stage,mem_union]
    exact Or.inl (Or.inr ⟨x,hm,rfl⟩)
  inv_mem' := by
    intro x hx
    obtain ⟨m,hm⟩ := mem_carrier.mp hx
    refine mem_carrier.mpr ⟨m+1,?_⟩
    simp only [stage,mem_union]
    exact Or.inr ⟨x,hm,rfl⟩

theorem countField_count (A : ℝ) : Countable (countField A) := by
  change (carrier A).Countable
  exact countable_iUnion (stage_count A)

def param (A : ℝ) : countField A := ⟨A,mem_carrier.mpr ⟨0,by simp [stage]⟩⟩

@[simp] theorem param_val (A : ℝ) : algebraMap (countField A) ℝ (param A)=A := rfl

end Putnam
end Stevic

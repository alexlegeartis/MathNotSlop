import Nullity
import RationalPair
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace Katai
noncomputable section

def rationalException (q : ℝ) (r s : ℚ) : Set ℝ := by
  classical
  exact if Admissible q (r:ℝ) ∧ Admissible q (s:ℝ) ∧ (r:ℝ)<(s:ℝ) then
    agreement q (r:ℝ) (s:ℝ) true true else ∅

def exceptional (q : ℝ) : Set ℝ :=
  {x | ∃ a b : ℝ,∃ ta tb : Bool,Admissible q a ∧ Admissible q b ∧ a<b ∧
    x∈agreement q a b ta tb}

theorem rationalException_zero {q : ℝ} (hq : 1<q) (r s : ℚ) :
    volume (rationalException q r s)=0 := by
  classical
  unfold rationalException
  split_ifs with h
  · exact agreement_volume_zero hq h.1 h.2.1 h.2.2 true true
  · simp

theorem exceptional_subset (q : ℝ) : exceptional q⊆⋃ r : ℚ,⋃ s : ℚ,rationalException q r s := by
  intro x hx
  obtain ⟨a,b,ta,tb,ha,hb,hab,hagree⟩ := hx
  obtain ⟨r,s,hr,hs,hrs,hx⟩ := rational_pair ha hb hab hagree
  refine mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨s,?_⟩⟩
  classical
  unfold rationalException
  rw [if_pos ⟨hr,hs,hrs⟩]
  exact hx

theorem exceptional_volume_zero {q : ℝ} (hq : 1<q) : volume (exceptional q)=0 := by
  apply measure_mono_null (exceptional_subset q)
  exact measure_iUnion_null (fun r : ℚ=>measure_iUnion_null (fun s : ℚ=>rationalException_zero hq r s))

-- A single full-measure set works for all ordered distinct thresholds and
-- for all independent choices of the two tie conventions.
theorem simultaneous_ordered {q : ℝ} (hq : 1<q) :
    ∀ᵐ x ∂(volume : Measure ℝ),x∈Icc 0 (L q) →
      ∀ a b : ℝ,∀ ta tb : Bool,Admissible q a → Admissible q b → a<b →
        ¬(∀ n : ℕ,expansion q a ta x n=expansion q b tb x n) := by
  have he : ∀ᵐ x ∂(volume : Measure ℝ),x∉exceptional q := by
    exact ae_iff.mpr (by simpa using exceptional_volume_zero hq)
  filter_upwards [he] with x hx hx'
  intro a b ta tb ha hb hab h
  exact hx ⟨a,b,ta,tb,ha,hb,hab,hx',h⟩

theorem simultaneous_distinct {q : ℝ} (hq : 1<q) :
    ∀ᵐ x ∂(volume : Measure ℝ),x∈Icc 0 (L q) →
      ∀ a b : ℝ,∀ ta tb : Bool,Admissible q a → Admissible q b → a≠b →
        ∃ n : ℕ,expansion q a ta x n≠expansion q b tb x n := by
  filter_upwards [simultaneous_ordered hq] with x hx hx'
  intro a b ta tb ha hb hab
  by_contra! h
  rcases lt_or_gt_of_ne hab with hlt|hlt
  · exact hx hx' a b ta tb ha hb hlt h
  · exact hx hx' b a tb ta hb ha hlt (fun n=>(h n).symm)

#print axioms simultaneous_distinct
end
end Katai

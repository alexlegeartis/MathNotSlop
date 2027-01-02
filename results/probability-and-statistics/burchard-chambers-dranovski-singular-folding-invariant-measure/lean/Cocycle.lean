import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace FoldDK
open Function
variable {X : Type*}
lemma orbit_mass (T : X → X) (m : X → ℝ) (s : X → ℤ) (c : ℝ) (hc : 0 < c)
    (law : ∀ x, m (T x) = c ^ (s x) * m x) (x : X) (n : ℕ) :
    m (T^[n] x) = c ^ (∑ j ∈ Finset.range n, s (T^[j] x)) * m x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', law, ih, Finset.sum_range_succ, zpow_add₀ hc.ne']
    ring
lemma bounded_mass (c : ℝ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℤ, |t| ≤ 4 → ε ≤ c ^ t := by
  let S := Finset.Icc (-4 : ℤ) 4
  have ne : S.Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨by decide,by decide⟩⟩
  refine ⟨S.inf' ne (fun t => c ^ t),?_,?_⟩
  · obtain ⟨t,_,e⟩ := Finset.exists_mem_eq_inf' (s := S) ne (fun t => c ^ t)
    rw [e]; exact zpow_pos hc t
  · intro t ht
    exact Finset.inf'_le _ (Finset.mem_Icc.mpr (abs_le.mp ht) : t ∈ S)
end FoldDK

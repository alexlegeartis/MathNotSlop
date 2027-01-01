import SmoothRegular
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace Sakata
open Set Filter
open scoped Topology
lemma X_finrank (n : ℕ) : Module.finrank ℝ (X n) = n+3 := by
  simp only [X,Module.finrank_prod,Module.finrank_self,Module.finrank_pi,Fintype.card_fin]
  omega
lemma level_frontier {n : ℕ} (F : X n → ℝ) (hc : Continuous F)
    (hr : ∀ x, F x = 1 → fderiv ℝ F x ≠ 0) :
    frontier {x | F x ≤ 1} = {x | F x = 1} := by
  have hclosed : IsClosed {x | F x ≤ 1} := isClosed_le hc continuous_const
  rw [frontier,hclosed.closure_eq]
  ext x
  constructor
  · rintro ⟨hle,hn⟩
    change F x = 1
    apply le_antisymm hle
    by_contra! h
    apply hn
    have ho : IsOpen {y | F y < 1} := isOpen_lt hc continuous_const
    exact interior_maximal (show {y | F y < 1} ⊆ {y | F y ≤ 1} from
      fun y hy => (show F y < 1 from hy).le) ho h
  · intro hx
    change F x = 1 at hx
    refine ⟨hx.le,?_⟩
    intro hu
    have hm : IsLocalMax F x := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hu] with y hy
      exact (show F y ≤ 1 from hy).trans hx.ge
    exact hr x hx hm.fderiv_eq_zero
lemma curved_frontier {n : ℕ} {K : Set (X n)} (h : Curved K) :
    ∃ F : X n → ℝ, ContDiff ℝ ((⊤:ENat):WithTop ENat) F ∧
      K = {x | F x ≤ 1} ∧ frontier K = {x | F x = 1} ∧
      (∀ x, F x = 1 → fderiv ℝ F x ≠ 0) ∧
      (∀ x v, v ≠ 0 → ∃ d : ℝ → ℝ,
        (∀ t, HasDerivAt (fun s : ℝ => F (x+s•v)) (d t) t) ∧
        ∃ q, HasDerivAt d q 0 ∧ 0 < q) := by
  obtain ⟨F,hf,rfl,hr,hq⟩ := h
  exact ⟨F,hf,rfl,level_frontier F hf.continuous hr,hr,hq⟩
end Sakata

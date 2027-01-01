import Compact
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
open Set MeasureTheory Finset
namespace Compression
abbrev E (m : ℕ) := Fin m → ℂ
variable {m : ℕ} {K : Set (E m)}
theorem pad {x : E m} (hx : x ∈ convexHull ℝ K) (z₀ : E m) (hz₀ : z₀ ∈ K) :
    ∃ (z : Fin (2*m+1) → E m) (w : Fin (2*m+1) → ℝ),
      (∀ i, z i ∈ K) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • z i = x := by
  classical
  obtain ⟨ι,fi,z,w,sub,ind,pos,one,repr⟩ := eq_pos_convex_span_of_mem_convexHull hx
  letI : Fintype ι := fi
  have hc : Fintype.card ι ≤ 2*m+1 := by
    refine ind.card_le_finrank_succ.trans (Nat.add_le_add_right ?_ 1)
    refine (Submodule.finrank_le _).trans ?_
    simp [E, Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm]
  let e : ι ↪ Fin (2*m+1) := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hc)
  let Z := Function.extend e z (fun _ => z₀)
  let W := Function.extend e w (fun _ => (0:ℝ))
  have ze (i : ι) : Z (e i) = z i := e.injective.extend_apply _ _ _
  have we (i : ι) : W (e i) = w i := e.injective.extend_apply _ _ _
  have off (i) (hi : i ∉ Set.range e) : W i = 0 := by
    unfold W Function.extend
    rw [dif_neg (show ¬ ∃ j, e j = i from hi)]
  refine ⟨Z,W,?_,?_,?_,?_⟩
  · intro i
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      rw [ze]; exact sub (Set.mem_range_self _)
    · unfold Z Function.extend
      rw [dif_neg (show ¬ ∃ j, e j = i from h)]
      exact hz₀
  · intro i
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      rw [we]; exact (pos j).le
    · exact (off i h).ge
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
      (fun i _ hi => off i (fun ⟨j,hj⟩ => hi (Finset.mem_map.mpr ⟨j,mem_univ _,hj⟩))), Finset.sum_map]
    simpa only [we] using one
  · have hzero (i) (_ : i ∈ Finset.univ) (hi : i ∉ Finset.univ.map e) : W i • Z i = 0 := by
      rw [off i (fun ⟨j,hj⟩ => hi (Finset.mem_map.mpr ⟨j,mem_univ _,hj⟩)), zero_smul]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) hzero, Finset.sum_map]
    simpa only [we, ze] using repr

theorem bary {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    (closed : IsClosed (convexHull ℝ K)) {f : α → E m} (hf : Integrable f μ)
    (mem : ∀ᵐ a ∂μ, f a ∈ K) : (⨍ a, f a ∂μ) ∈ convexHull ℝ K :=
  (convex_convexHull ℝ K).average_mem closed
    (mem.mono fun _ ha => subset_convexHull ℝ K ha) hf
end Compression

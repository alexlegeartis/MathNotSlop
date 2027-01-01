import CompactModel
open Set Metric
open scoped ENNReal
namespace BG
noncomputable section

/-- Established Clarkson (1936), Hanner (1956), and usual duality for uniform
    smoothness; finite-dimensional ℓp with 1<p<∞. Not a distance premise. -/
def LpClassicalInput : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1≤p)], 1<p.toReal →
    UniformConvexSpace (E p) ∧ UniformSmooth (E p)

/-- Full finite-dimensional refutation for every real p in (1,2), one C for all
    positive powers simultaneously, and the same point zero. -/
theorem compact_example (prior : LpClassicalInput) (p : ℝ≥0∞)
    [Fact (1≤p)] (hp : 1<p.toReal) (hp2 : p.toReal<2) :
    CompleteSpace (E p) ∧ UniformConvexSpace (E p) ∧ UniformSmooth (E p) ∧
    ∃ C : Set (E p), C.Nonempty ∧ IsCompact C ∧ IsClosed C ∧ (0:E p)∉C ∧
      DCSet C ∧ DCRepresentable C ∧
        ∀ α : ℝ, 0<α → ¬LocalDC (fun x => (infDist x C)^α) 0 := by
  obtain ⟨hc,hs⟩ := prior p hp
  letI : UniformConvexSpace (E p) := hc
  let g := makeGaps hp hp2
  have hp0 : 0<p.toReal := by linarith
  refine ⟨inferInstance,hc,hs,compactC p g,example_nonempty p g,example_compact p hp0 g,
    (example_compact p hp0 g).isClosed,example_not_zero p hp0 g,
    example_dc_set p hp0 g,example_repr p hp0 g,?_⟩
  intro α ha
  exact compact_no_dc p hp0 g ha

theorem compact_example_real (prior : LpClassicalInput) (p : ℝ) (hp : 1<p) (hp2 : p<2) :
    letI : Fact (1≤ENNReal.ofReal p) := ⟨by
      rw [←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
    CompleteSpace (E (ENNReal.ofReal p)) ∧ UniformConvexSpace (E (ENNReal.ofReal p)) ∧
    UniformSmooth (E (ENNReal.ofReal p)) ∧
    ∃ C : Set (E (ENNReal.ofReal p)), C.Nonempty ∧ IsCompact C ∧ IsClosed C ∧
      (0:E (ENNReal.ofReal p))∉C ∧ DCSet C ∧ DCRepresentable C ∧
      ∀ α : ℝ, 0<α → ¬LocalDC (fun x => (infDist x C)^α) 0 := by
  letI : Fact (1≤ENNReal.ofReal p) := ⟨by rw [←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  have he : (ENNReal.ofReal p).toReal=p := ENNReal.toReal_ofReal (by linarith)
  exact compact_example prior _ (he.symm ▸ hp) (he.symm ▸ hp2)

end
end BG

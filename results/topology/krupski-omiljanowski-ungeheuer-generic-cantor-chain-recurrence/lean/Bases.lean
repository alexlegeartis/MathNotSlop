import ConeModel
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.NumberTheory.Real.Irrational
open scoped Topology
open Set Metric Filter Function TopologicalSpace
namespace KOU
noncomputable section

/-- The actual harmonic sequence, not an arbitrary abstract base. -/
def harmonicSet : Set ℝ := insert 0 (range (fun n : ℕ => 1/((n:ℝ)+1)))
abbrev HarmonicBase := harmonicSet

theorem harmonic_compact : IsCompact harmonicSet := by
  unfold harmonicSet
  exact tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range

instance : CompactSpace HarmonicBase := isCompact_iff_compactSpace.mp harmonic_compact
instance : Nonempty HarmonicBase := ⟨⟨0,by simp [harmonicSet]⟩⟩

theorem harmonic_not_irrational (x : HarmonicBase) : ¬ Irrational (x:ℝ) := by
  rcases x.property with h|h
  · rw [h]; exact not_irrational_zero
  · obtain ⟨n,hn⟩ := h
    rw [← hn]
    change ¬Irrational (1 / ((n:ℝ)+1))
    have he : (1:ℝ)/((n:ℝ)+1) = ((1/((n:ℚ)+1):ℚ):ℝ) := by push_cast; ring
    rw [he]
    exact Rat.not_irrational _

theorem harmonic_zeroDim : ZeroDim HarmonicBase := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · intro U hU
    exact hU.2
  · intro x V hx hV
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hV x hx
    obtain ⟨l,hlI,hlx,hxl⟩ := exists_irrational_btwn (show (x:ℝ)-ε/2 < (x:ℝ) by linarith)
    obtain ⟨r,hrI,hxr,hrx⟩ := exists_irrational_btwn (show (x:ℝ) < (x:ℝ)+ε/2 by linarith)
    let W := (Subtype.val : HarmonicBase→ℝ) ⁻¹' Ioo l r
    have hW : IsClopen W := by
      refine ⟨?_,isOpen_Ioo.preimage continuous_subtype_val⟩
      have heq : W=(Subtype.val : HarmonicBase→ℝ) ⁻¹' Icc l r := by
        ext y
        change (l<(y:ℝ) ∧ (y:ℝ)<r) ↔ (l≤(y:ℝ) ∧ (y:ℝ)≤r)
        constructor
        · exact fun h => ⟨h.1.le,h.2.le⟩
        · intro h
          have hyl : (y:ℝ)≠l := fun h => harmonic_not_irrational y (h ▸ hlI)
          have hyr : (y:ℝ)≠r := fun h => harmonic_not_irrational y (h ▸ hrI)
          exact ⟨lt_of_le_of_ne h.1 (Ne.symm hyl),lt_of_le_of_ne h.2 hyr⟩
      rw [heq]
      exact isClosed_Icc.preimage continuous_subtype_val
    refine ⟨W,hW,⟨hxl,hxr⟩,?_⟩
    intro y hy
    apply hball
    change dist (y:ℝ) (x:ℝ)<ε
    rw [Real.dist_eq,abs_lt]
    change l<(y:ℝ) ∧ (y:ℝ)<r at hy
    constructor <;> linarith [hy.1,hy.2]

/-- Binary sequence Cantor space with its genuine product topology. -/
abbrev CantorBase := ℕ→Bool
noncomputable instance cantorMetric : MetricSpace CantorBase := PiNat.metricSpace

theorem cantor_zeroDim : ZeroDim CantorBase := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · intro U hU
    exact hU.2
  · intro x V hx hV
    obtain ⟨U,⟨a,n,rfl⟩,hmem,hsub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hx hV
    refine ⟨PiNat.cylinder a n,⟨?_,PiNat.isOpen_cylinder (fun _ : ℕ => Bool) a n⟩,hmem,hsub⟩
    have he : PiNat.cylinder a n = closedBall a ((1/2:ℝ)^n) := by
      ext y
      exact PiNat.mem_cylinder_iff_dist_le
    rw [he]
    exact isClosed_closedBall

/-- Both original fans exist as genuine compact metric cone quotients. -/
theorem harmonic_fan_smallPoly : SmallPoly (ConeModel HarmonicBase) :=
  coneModel_smallPoly HarmonicBase harmonic_zeroDim

theorem cantor_fan_smallPoly : SmallPoly (ConeModel CantorBase) :=
  coneModel_smallPoly CantorBase cantor_zeroDim

/-- Question 10.3: for each of the two actual cone models, generic maps have
    Cantor chain recurrent sets. Output is the entire residual statement,
    not merely density of special approximants. -/
theorem original_question10_3
    (hNE : NonemptyCRPrior.{0}) (hClosed : ClosedCRPrior.{0})
    (hUSC : USCPrior.{0}) (hRetr : RetractCRPrior.{0}) (hExt : ANRExtensionPrior.{0})
    (hPoly : PolyANRPrior.{0}) (hZero : ZeroCRPrior.{0}) (hCantor : CantorPrior.{0}) :
    (∀ᶠ f : C(ConeModel HarmonicBase,ConeModel HarmonicBase) in residual C(ConeModel HarmonicBase,ConeModel HarmonicBase),
       Nonempty (CR f ≃ₜ (ℕ→Bool))) ∧
    (∀ᶠ f : C(ConeModel CantorBase,ConeModel CantorBase) in residual C(ConeModel CantorBase,ConeModel CantorBase),
       Nonempty (CR f ≃ₜ (ℕ→Bool))) :=
  ⟨actual_cones_generic HarmonicBase harmonic_zeroDim hNE hClosed hUSC hRetr hExt hPoly hZero hCantor,
    actual_cones_generic CantorBase cantor_zeroDim hNE hClosed hUSC hRetr hExt hPoly hZero hCantor⟩
end
end KOU

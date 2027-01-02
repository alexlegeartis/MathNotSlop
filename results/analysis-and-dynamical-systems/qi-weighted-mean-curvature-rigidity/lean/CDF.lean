import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
open Set MeasureTheory
noncomputable section
namespace QiScalar
def lengthCDF (x y : ℝ) (Y : ℝ → ℝ) (t : ℝ) :=
  (volume.restrict (Ioc x y)).real {u | Y u ≤ t}
theorem length_concave {x y : ℝ} {Y : ℝ → ℝ} (hc : Continuous Y)
    (hv : ConvexOn ℝ (Icc x y) Y) (hz : ∃ u ∈ Icc x y, Y u = 0) :
    ConcaveOn ℝ (Ici 0) (lengthCDF x y Y) := by
  let L := fun t : ℝ => {u ∈ Icc x y | Y u ≤ t}
  have rep (t : ℝ) (ht : 0 ≤ t) :
      ∃ l r, IsLeast (L t) l ∧ IsGreatest (L t) r ∧ lengthCDF x y Y t = r-l := by
    obtain ⟨u,hu,h0⟩ := hz
    have hn : (L t).Nonempty := ⟨u,hu,h0.le.trans ht⟩
    have hcl : IsClosed {v | Y v ≤ t} := isClosed_le hc continuous_const
    have hk : IsCompact (L t) := isCompact_Icc.inter_right hcl
    obtain ⟨l,hl⟩ := hk.exists_isLeast hn
    obtain ⟨r,hr⟩ := hk.exists_isGreatest hn
    have eq : L t = Icc l r := by
      exact Subset.antisymm (fun _ h => ⟨hl.2 h,hr.2 h⟩)
        ((hv.convex_le t).ordConnected.out hl.1 hr.1)
    refine ⟨l,r,hl,hr,?_⟩
    unfold lengthCDF Measure.real
    rw [restrict_Ioc_eq_restrict_Icc, Measure.restrict_apply hcl.measurableSet,inter_comm]
    change volume.real (L t) = _
    rw [eq,Real.volume_real_Icc_of_le (hl.2 hr.1)]
  refine ⟨convex_Ici _,?_⟩
  intro u hu v hv' a b ha hb hab
  have mem (i j : ℝ) (hi : i ∈ L u) (hj : j ∈ L v) : a*i+b*j ∈ L (a*u+b*v) := by
    refine ⟨hv.1 hi.1 hj.1 ha hb hab,?_⟩
    exact (hv.2 hi.1 hj.1 ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hi.2 ha) (mul_le_mul_of_nonneg_left hj.2 hb))
  obtain ⟨l,r,hl,hr,eu⟩ := rep u hu
  obtain ⟨m,n,hm,hn,ev⟩ := rep v hv'
  obtain ⟨p,q,hp,hq,ew⟩ := rep (a*u+b*v) (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv'))
  simp only [smul_eq_mul,eu,ev,ew]
  linarith [hp.2 (mem l m hl.1 hm.1),hq.2 (mem r n hr.1 hn.1)]
end QiScalar

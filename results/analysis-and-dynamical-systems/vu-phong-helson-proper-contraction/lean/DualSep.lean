import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
open TopologicalSpace NormedSpace Set
namespace HelsonAux
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma dual_sep [SeparableSpace Y] (hr : Function.Surjective (inclusionInDoubleDual ℂ Y)) :
    SeparableSpace (StrongDual ℂ Y) := by
  let x := denseSeq Y
  choose f hb hf using fun n : ℕ => exists_dual_vector'' ℂ (x n)
  let P := Submodule.span ℂ (range f)
  let S := P.topologicalClosure
  have hsep : IsSeparable (P : Set (StrongDual ℂ Y)) :=
    (countable_range f).isSeparable.span
  have hclosed : IsClosed (S : Set (StrongDual ℂ Y)) := P.isClosed_topologicalClosure
  letI : IsClosed (S : Set (StrongDual ℂ Y)) := hclosed
  apply isSeparable_univ_iff.mp
  apply hsep.closure.mono
  intro g _
  change g ∈ S
  by_contra hn
  have hne : S.mkQL g ≠ 0 := fun h => hn ((Submodule.Quotient.mk_eq_zero S).mp h)
  have hnrm : ‖S.mkQL g‖≠0 := by
    intro h
    exact hn ((QuotientAddGroup.norm_mk_eq_zero (S:=S.toAddSubgroup) (m:=g)).mp h)
  obtain ⟨L,_,hl⟩ := exists_dual_vector ℂ (S.mkQL g) hnrm
  obtain ⟨y,hy⟩ := hr (L.comp S.mkQL)
  have hz (n : ℕ) : f n y = 0 := by
    have hn' : f n ∈ S := P.le_topologicalClosure (Submodule.subset_span (mem_range_self n))
    have he : S.mkQL (f n) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hn'
    change inclusionInDoubleDual ℂ Y y (f n) = 0
    rw [hy,ContinuousLinearMap.comp_apply,he,map_zero]
  have hy0 : y = 0 := by
    by_contra hy0
    have hp := norm_pos_iff.mpr hy0
    obtain ⟨n,h⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq Y) y (‖y‖/3) (by linarith)
    change dist y (x n) < _ at h
    rw [dist_eq_norm_sub] at h
    have H := (f n).le_opNorm (x n-y)
    rw [map_sub,hz,sub_zero,hf,norm_algebraMap',norm_norm,norm_sub_rev] at H
    have H' := mul_le_mul_of_nonneg_right (hb n) (norm_nonneg (y-x n))
    linarith [norm_sub_norm_le y (x n)]
  have H : g y = L (S.mkQL g) := congrArg (fun b : StrongDual ℂ (StrongDual ℂ Y) => b g) hy
  rw [hy0,map_zero,hl] at H
  exact hnrm (by have HH := congrArg Complex.re H.symm; simpa using HH)
end HelsonAux

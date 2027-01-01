import Normalize
import Version

open MeasureTheory Set Filter Topology
open scoped BigOperators
noncomputable section
namespace BlockSums

/-- Literal equal-sized block sum for arbitrary m,k, as in the
original conjecture. The index is j*m+i (zero-based). -/
def blocks (m k : ℕ) (x : V (k*m)) (j : Fin k) : ℝ :=
  ∑ i : Fin m,x ⟨j.val*m+i.val,by
    have H1 : j.val*m+i.val<j.val*m+m := Nat.add_lt_add_left i.isLt _
    have H2 : j.val*m+m≤k*m := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right m (by omega)
    exact H1.trans_le H2⟩

def Conjecture : Prop :=
  ∀ m k : ℕ, 0<m → 0<k → ∀ F : V (k*m)→ℝ, IsDensity F →
    SchurConcave F → HasSchurDensity (Measure.map (blocks m k) (density F))

theorem blocks22 : blocks 2 2=block := by
  funext x j
  fin_cases j <;> simp [blocks,block,Fin.sum_univ_two]

theorem D_has_interior : (interior D).Nonempty := by
  refine ⟨(0:V 4),?_⟩
  rw [mem_interior_iff_mem_nhds]
  have Hc : ∀ᶠ x in 𝓝 (0:V 4), |mean x|<1 := by
    exact mean_cont.abs.continuousAt.eventually (Iio_mem_nhds (by norm_num [mean]))
  have Hl : ∀ i : Fin 4, ∀ᶠ x in 𝓝 (0:V 4), -1<x i-mean x := by
    intro i
    exact ((continuous_apply i).sub mean_cont).continuousAt.eventually
      (Ioi_mem_nhds (by norm_num [mean]))
  filter_upwards [Hc,Filter.eventually_all.mpr Hl] with x hc hl
  exact ⟨hc.le,Or.inl fun i=>(hl i).le⟩

theorem f_vanish {x : V 4} (h : x∉D) : f x=0 := by
  classical
  simp [f,h]

/-- Entire geometric counterexample, including exact probability mass
and absence of ANY Schur-concave Lebesgue density version, with no
external theorem assumptions. -/
theorem geometric_counterexample :
    IsDensity f ∧ SchurConcave f ∧ IsCompact D ∧ (interior D).Nonempty ∧
    (∀ x∉D,f x=0) ∧ volume D=128 ∧ IsDensity g ∧
    Measure.map block (density f)=density g ∧ g p-g q=1/384 ∧
    ¬ HasSchurDensity (Measure.map block (density f)) := by
  refine ⟨f_density,f_schur,D_compact,D_has_interior,fun x h=>f_vanish h,
    D_volume,g_density,pair_sum_density,gap_value,?_⟩
  rw [pair_sum_density]
  exact g_no_density_version

theorem conjecture_false : ¬ Conjecture := by
  intro H
  have h := H 2 2 (by decide) (by decide) f f_density f_schur
  rw [blocks22,pair_sum_density] at h
  exact g_no_density_version h

end BlockSums

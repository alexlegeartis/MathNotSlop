import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic
open Set Filter Function Finset Submodule Cardinal TopologicalSpace
open scoped ENNReal Cardinal Topology BigOperators
namespace Fonf
noncomputable section

-- The actual real Hilbert space ℓ²(N), rather than an unspecified
-- infinite-dimensional model with assumed cardinal properties.
abbrev H2 := lp (fun _ : ℕ=>ℝ) (2:ℝ≥0∞)

def coordVector (n : ℕ) : H2 := lp.single 2 n 1
def denseGenerators : Set H2 := Set.range coordVector

theorem denseGenerators_countable : denseGenerators.Countable := Set.countable_range _
theorem denseGenerators_span_dense : Dense (span ℝ denseGenerators : Set H2) := by
  intro f
  apply mem_closure_of_tendsto (lp.hasSum_single (p:=2) (by norm_num) f)
  apply Eventually.of_forall
  intro F
  apply Submodule.sum_mem
  intro i _
  have h : lp.single 2 i (f i) = (f i) • coordVector i := by
    unfold coordVector
    rw [←lp.single_smul]
    simp
  rw [h]
  exact Submodule.smul_mem _ _ (subset_span (mem_range_self _))

theorem H2_separable : SeparableSpace H2 := by
  apply isSeparable_univ_iff.mp
  rw [←denseGenerators_span_dense.closure_eq]
  exact (denseGenerators_countable.isSeparable.span (R:=ℝ)).closure

-- Infinite geometric vectors are square summable, and all their finite
-- subfamilies are independent by the standard (formalized) Vandermonde lemma.
def geometricVector (t : Set.Ioo (0:ℝ) 1) : H2 := by
  refine ⟨fun n=>t.val^n,?_⟩
  apply memℓp_gen
  have ht0 : 0<t.val := t.property.1
  have ht1 : t.val<1 := t.property.2
  simp only [ENNReal.toReal_ofNat,Real.norm_eq_abs,abs_pow,abs_of_pos ht0,Real.rpow_two]
  simp_rw [←pow_mul, Nat.mul_comm _ 2,pow_mul]
  exact summable_geometric_of_lt_one (sq_nonneg t.val) (by nlinarith)

@[simp] theorem geometricVector_apply (t : Set.Ioo (0:ℝ) 1) (n : ℕ) :
    geometricVector t n=t.val^n := rfl

theorem geometric_independent_fin {n : ℕ} (f : Fin n→Set.Ioo (0:ℝ) 1) (hf : Injective f) :
    LinearIndependent ℝ (fun i=>geometricVector (f i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h
  have hpow (k : Fin n) : ∑ j : Fin n,g j*(f j).val^(k:ℕ)=0 := by
    let L : H2→ₗ[ℝ]ℝ := lp.evalₗ (fun _ : ℕ=>ℝ) 2 (k:ℕ)
    have hh := congrArg L h
    rw [map_sum,map_zero] at hh
    simpa [L,map_smul,smul_eq_mul,lp.evalₗ_apply] using hh
  have hzero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (Subtype.val_injective.comp hf) hpow
  intro i
  exact congrFun hzero i

theorem geometric_independent : LinearIndependent ℝ geometricVector := by
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro F
  classical
  let e := Fintype.equivFin F
  have h := geometric_independent_fin (fun i => (e.symm i).val) (Subtype.val_injective.comp e.symm.injective)
  simpa [Function.comp_def] using h.comp e e.injective

theorem H2_rank : Module.rank ℝ H2=𝔠 := by
  apply le_antisymm
  · have hmk : #H2≤#(ℕ→ℝ) := Cardinal.mk_le_of_injective (f:=fun f : H2=>⇑f) Subtype.val_injective
    have hfun : #(ℕ→ℝ)=𝔠 := by simp [Cardinal.mk_arrow,Cardinal.mk_nat,Cardinal.mk_real,Cardinal.continuum_power_aleph0]
    exact (rank_le_card _ _).trans (hmk.trans_eq hfun)
  · have h := geometric_independent.cardinal_le_rank
    rwa [Cardinal.mk_Ioo_real (by norm_num : (0:ℝ)<1)] at h

theorem H2_rank_large : ℵ₀<Module.rank ℝ H2 := by rw [H2_rank]; exact Cardinal.aleph0_lt_continuum

#print axioms H2_separable
#print axioms denseGenerators_span_dense
#print axioms H2_rank
end
end Fonf

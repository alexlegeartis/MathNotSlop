import Scope
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace BF
noncomputable section

-- The named coordinate vectors really are the ordinary product-coordinate
-- basis: this expansion certifies the rational coefficients and all normals.
theorem coordinate_expansion {m d : ℕ} (p : Space m d) :
    p=(∑ i : Fin m,p.1.1 i•unitX m d i)+(∑ j : Fin d,p.1.2 j•unitY m d j)+p.2•unitS m d := by
  apply Prod.ext
  · apply Prod.ext
    · funext i
      simp [unitX,unitY,unitS,Prod.fst_sum,Pi.smul_apply,smul_eq_mul,Finset.sum_ite_eq']
    · funext j
      simp [unitX,unitY,unitS,Prod.fst_sum,Prod.snd_sum,Pi.smul_apply,smul_eq_mul,Finset.sum_ite_eq']
  · simp [unitX,unitY,unitS,Prod.snd_sum]

def vectorOf {m d : ℕ} (v : Space m d→ₗ[ℝ]ℝ) : Space m d :=
  ((fun i=>v (unitX m d i),fun j=>v (unitY m d j)),v (unitS m d))

theorem vector_representation {m d : ℕ} (v : Space m d→ₗ[ℝ]ℝ) : dotDirection m d (vectorOf v)=v := by
  apply LinearMap.ext; intro x
  rw [dotDirection_apply]
  conv_rhs => rw [coordinate_expansion x]
  simp [vectorOf,_root_.map_sum,map_smul,smul_eq_mul,mul_comm]

theorem vectorOf_ne_zero {m d : ℕ} {v : Space m d→ₗ[ℝ]ℝ} (hv : v≠0) : vectorOf v≠0 := by
  intro h; apply hv
  rw [←vector_representation v,h]
  apply LinearMap.ext; intro x
  simp [dotDirection_apply]

theorem dot_unitS (m d : ℕ) : dotDirection m d (unitS m d)=identityDirection m d := by
  apply LinearMap.ext; intro x
  simp [dotDirection_apply,unitS,identityDirection]

-- Finite-row gauges coincide with the source's ordinary Minkowski functional.
def minkowskiGauge {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) (x : E) : ℝ :=
    sInf {t : ℝ | 0<t ∧ x∈t•S}

theorem rowMax_mem_smul_iff {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    (F : ι→(E→ₗ[ℝ]ℝ)) (x : E) {t : ℝ} (ht : 0<t) :
    x∈t•{y | rowMax F y≤1} ↔ rowMax F x≤t := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [rowMax_smul F ht.le]
    exact (mul_le_mul_of_nonneg_left hy ht.le).trans_eq (mul_one t)
  · intro hx
    refine ⟨t⁻¹•x,?_,?_⟩
    · change rowMax F (t⁻¹•x)≤1
      rw [rowMax_smul F (inv_nonneg.mpr ht.le)]
      exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr ht.le)).trans_eq (inv_mul_cancel₀ ht.ne')
    · dsimp; rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]

theorem rowMax_eq_minkowski {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    (F : ι→(E→ₗ[ℝ]ℝ)) (i0 : ι) (h0 : F i0=0) (x : E) :
    minkowskiGauge {y | rowMax F y≤1} x=rowMax F x := by
  let U : Set ℝ := {t | 0<t ∧ x∈t•{y | rowMax F y≤1}}
  have hnon := rowMax_nonneg F i0 h0 x
  have hl : ∀ t∈U,rowMax F x≤t := fun _ h=>(rowMax_mem_smul_iff F x h.1).mp h.2
  have hn : U.Nonempty := by
    refine ⟨rowMax F x+1,by linarith,(rowMax_mem_smul_iff F x (by linarith)).mpr (by linarith)⟩
  change sInf U=rowMax F x
  apply le_antisymm _ (le_csInf hn hl)
  by_contra! h
  let t := (rowMax F x+sInf U)/2
  have ht : 0<t := by unfold t; linarith
  have htu : t∈U := ⟨ht,(rowMax_mem_smul_iff F x ht).mpr (by unfold t; linarith)⟩
  have hh := csInf_le (show BddBelow U from ⟨_,hl⟩) htu
  unfold t at hh; linarith

theorem gA_is_gauge (α : ℝ) (m : ℕ) (x : X m) : minkowskiGauge (A α m) x=gA α m x :=
  rowMax_eq_minkowski (aForm α m) none rfl x

theorem gB_is_gauge (α : ℝ) (d : ℕ) (z : Z d) : minkowskiGauge (B α d) z=gB α d z :=
  rowMax_eq_minkowski (bForm α d) none rfl z

#print axioms coordinate_expansion
#print axioms vector_representation
#print axioms gA_is_gauge
#print axioms gB_is_gauge
end
end BF

module
public import Rotations
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Order.Filter.Finite
@[expose] public section
open scoped Matrix BigOperators Topology
open Matrix Finset Filter Set
namespace TetraGeom

theorem proper_closed : IsClosed {R : M | Proper R} := by
  have h1 : IsClosed {R : M | Rᵀ*R=1} :=
    isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  have h2 : IsClosed {R : M | R.det=1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  exact h1.inter h2

theorem ortho_entry_bound {R : M} (h : Ortho R) (i j : Fin 3) :
    R i j ∈ Set.Icc (-1:ℝ) 1 := by
  have hh := congrFun (congrFun h j) j
  change (∑ k : Fin 3,R k j*R k j)=_ at hh
  simp at hh
  have hi := Finset.single_le_sum (f:=fun k : Fin 3=>R k j*R k j)
    (fun k _=>mul_self_nonneg (R k j)) (mem_univ i)
  rw [hh] at hi
  exact ⟨by nlinarith,by nlinarith⟩

theorem proper_compact : IsCompact {R : M | Proper R} := by
  apply (isCompact_Icc (α:=ℝ) (a:=-1) (b:=1)).matrix.of_isClosed_subset proper_closed
  intro R hR i j
  exact ortho_entry_bound hR.1 i j

theorem val_cont (P Q : Tet) (i j : Fin 4) :
    Continuous (fun R : M=>dot (P.normal i) (R *ᵥ Q.vertex j)) := by
  unfold dot Matrix.mulVec dotProduct
  apply continuous_finsetSum
  intro a ha
  apply continuous_const.mul
  apply continuous_finsetSum
  intro b hb
  exact (continuous_apply_apply a b).mul continuous_const

theorem support_cont (P Q : Tet) (i : Fin 4) : Continuous (fun R : M=>support P Q R i) := by
  unfold support
  exact Continuous.finset_sup'_apply Finset.univ_nonempty (fun j _=>val_cont P Q i j)

theorem energy_cont (P Q : Tet) : Continuous (energy P Q) := by
  unfold energy
  exact continuous_finsetSum _ fun i _=>support_cont P Q i

theorem proper_min (P Q : Tet) :
    ∃ R : M,Proper R ∧ ∀ S : M,Proper S → energy P Q R≤energy P Q S := by
  obtain ⟨R,hR,hm⟩ := proper_compact.exists_isMinOn ⟨1,proper_one⟩ (energy_cont P Q).continuousOn
  exact ⟨R,hR,fun S hS=>hm hS⟩

theorem ratC_cont : Continuous ratC := by
  unfold ratC
  exact (continuous_const.sub (continuous_id.pow 2)).div
    (continuous_const.add (continuous_id.pow 2)) (fun t=>ne_of_gt (rat_denom_pos t))
theorem ratS_cont : Continuous ratS := by
  unfold ratS
  exact (continuous_const.mul continuous_id).div
    (continuous_const.add (continuous_id.pow 2)) (fun t=>ne_of_gt (rat_denom_pos t))

theorem six_cont (b : Fin 6) : Continuous (fun t : ℝ=>six (ratC t) (ratS t) b) := by
  apply continuous_matrix
  intro i j
  fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [six,Xrot,Yrot,Zrot] <;>
    first | exact continuous_const | exact ratC_cont | exact ratS_cont | exact ratS_cont.neg | exact ratS_cont.neg.neg

theorem rotation_val_cont (P Q : Tet) (R : M) (b : Fin 6) (i j : Fin 4) :
    Continuous (fun t : ℝ=>dot (P.normal i)
      ((six (ratC t) (ratS t) b*R) *ᵥ Q.vertex j)) :=
  (val_cont P Q i j).comp ((six_cont b).matrix_mul continuous_const)

#print axioms TetraGeom.proper_min
#print axioms TetraGeom.rotation_val_cont
end TetraGeom

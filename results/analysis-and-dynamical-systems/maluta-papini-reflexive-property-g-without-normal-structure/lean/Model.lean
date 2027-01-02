import Maximal
import Mathlib.Analysis.InnerProductSpace.l2Space
noncomputable section
open scoped BigOperators InnerProductSpace
open Set Filter Topology
namespace MP
abbrev H0 := lp (fun _ : ℕ => ℝ) 2
def basis : ℕ→H0 := fun i => lp.single 2 i 1
theorem basis_orth : Orthonormal ℝ basis := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  simp [basis,lp.inner_single_left,lp.single_apply,Pi.single_apply,eq_comm]
/-- The actual new equivalent real norm, as an additive group norm on ℓ² × ℝ. -/
def concreteNorm : AddGroupNorm (H0×ℝ) where
  toFun := N basis
  map_zero' := N_zero basis_orth
  add_le' := N_add basis_orth
  neg' := N_neg
  eq_zero_of_map_eq_zero' := fun p hp => (N_eq_zero basis_orth p).1 hp
theorem concreteNorm_eq (x : H0×ℝ) : concreteNorm x = N basis x := rfl
theorem norm_equiv (x : H0×ℝ) : ‖x‖/2≤concreteNorm x ∧ concreteNorm x≤3*‖x‖ :=
  ⟨N_lower x,N_upper basis_orth x⟩
theorem real_homog (a : ℝ) (x : H0×ℝ) :
    concreteNorm (a • x) = |a| * concreteNorm x := N_smul basis_orth a x
theorem original_questions (wc : WeakCompactness H0) :
    (∀ (A : Set (H0×ℝ)) (D : ℝ), 0<D → DiamAt basis A D → radius basis A univ<D) ∧
    DiametralAt basis (Cspike basis) 1 ∧
    (∀ (C : Set (H0×ℝ)) (D : ℝ), 0<D → DiametralAt basis C D → ¬ CompleteAt basis C D) ∧
    (∃ B : Set (H0×ℝ), Cspike basis⊆B ∧ Maximal (fun A => DiametralAt basis A 1) B ∧ ¬ CompleteAt basis B 1) :=
  ⟨fun _ _ hD hA => G_radius basis_orth wc hD hA,
    Cspike_diametral basis_orth,fun _ _ hD hC => no_complete_diametral basis_orth wc hD hC,
    maximal_not_complete basis_orth wc⟩
theorem self_jung : selfJung basis = 2 := selfJung_eq_two basis_orth
theorem spike_distances (i : ℕ) :
    concreteNorm (spike basis i)=1 ∧ concreteNorm (spike basis i-(0,-1/2))=1/2 :=
  ⟨N_spike basis_orth i,outside_center basis_orth i⟩
theorem spike_weak (x : H0) : Tendsto (fun n => inner ℝ (basis n) x) atTop (𝓝 0) := by
  have B := coord_cofinite basis_orth x
  rw [Nat.cofinite_eq_atTop] at B
  exact B.congr' (Eventually.of_forall (fun n => real_inner_comm (basis n) x))
theorem full_C_outside_center : ∀ a∈Cspike basis, concreteNorm (a-(0,-1/2)) ≤ 1/2 :=
  fun _ ha => outside_center_all basis_orth ha
end MP

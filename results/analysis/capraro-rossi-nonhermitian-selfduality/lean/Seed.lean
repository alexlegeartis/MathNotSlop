import Orbit
namespace Radius269
open Set Complex
open scoped ComplexConjugate
noncomputable def z : V := (⟨6/8,2/8⟩,⟨0,3/8⟩)
noncomputable def w : V := (⟨-2/8,-2/8⟩,⟨-4/8,5/8⟩)
noncomputable def seedPt (i : Fin 4) : V :=
  if i.val=0 then (1,0) else if i.val=1 then (0,1) else if i.val=2 then z else w
def atoms : Set V := ⋃ i : Fin 4, orbit (seedPt i)
lemma atom_mem (i : Fin 4) : seedPt i ∈ atoms := mem_iUnion.mpr ⟨i,orbit_mem _⟩
lemma atom_e1 : ((1,0) : V) ∈ atoms := atom_mem 0
lemma atom_e2 : ((0,1) : V) ∈ atoms := atom_mem 1
lemma atom_z : z ∈ atoms := atom_mem 2
lemma atom_w : w ∈ atoms := atom_mem 3
lemma atoms_stable : Stable atoms := by
  refine ⟨?_,?_,?_⟩
  · intro c hc x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨j,(orb_stable _).1 c hc x hj⟩
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨j,orb_J _ hj⟩
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨j,orb_C _ hj⟩
set_option maxHeartbeats 1500000 in
lemma finite_certificate (i j k : Fin 4) :
    normSq (form (seedPt i) (ocore (seedPt j) k)) ≤ 1 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [seedPt,ocore,z,w,J,C,form,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
lemma atoms_pair : PairBound atoms := by
  intro a ha b hb
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  obtain ⟨j,hj⟩ := mem_iUnion.mp hb
  apply orbit_left (orb_stable (seedPt j)) (seedPt i) 1 ?_ a hi b hj
  rintro y ⟨k,c,hc,rfl⟩
  rw [norm_smul2_form]
  exact (unit_mul_le hc (norm_nonneg _)).trans (sq_le_norm1 (finite_certificate i j k))
lemma asymmetry_sq : normSq (form z (D w)) = 4217/4096 := by
  norm_num [z,w,D,form,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
lemma asymmetry : 1 < ‖form z (D w)‖ := by
  by_contra! h
  have H := norm_le_sq h
  rw [asymmetry_sq] at H
  norm_num at H
end Radius269

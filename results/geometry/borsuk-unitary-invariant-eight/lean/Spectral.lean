import Weights
open scoped BigOperators
open Set
namespace Borsuk8

noncomputable def pairC (A B : Mat) : ℂ := ∑ i, ∑ j, A i j * star (B i j)

theorem parseval {U : Mat} (hU : Frame U) (v : Vec) :
    ∑ i, ov v (U i) = ns v := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ov, ns, Complex.normSq_eq_conj_mul_self]
  change (∑ k, star (ip v (U k)) * ip v (U k)) = ∑ i, star (v i)*v i
  -- Use conjugate orientation consistently and expand only finite sums.
  have e : ∑ k, star (ip v (U k)) * ip v (U k) = ∑ i, ∑ j,
      star (v i) * v j * ip (fun k => U k i) (fun k => U k j) := by
    simp only [ip, Fin.sum_univ_three, star_add, star_mul, star_star]
    ring
  rw [e]
  simp only [hU.2, Fin.sum_univ_three]
  norm_num [show (0:I) ≠ 2 by decide,show (1:I) ≠ 2 by decide,show (2:I) ≠ 0 by decide,show (2:I) ≠ 1 by decide]

noncomputable def weights (U W : Mat) : Wgt := fun i j => ov (U i) (W j)

theorem weights_ds {U W : Mat} (hU : Frame U) (hW : Frame W) : DS (weights U W) := by
  refine ⟨fun i j => ov_nonneg _ _, ?_, ?_⟩
  · intro i
    exact (parseval hW (U i)).trans (frame_unit hU i)
  · intro j
    calc
      ∑ i, weights U W i j = ∑ i, ov (W j) (U i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact ov_symm _ _
      _ = 1 := (parseval hU _).trans (frame_unit hW j)

theorem proj_pair (u v : Vec) : pairC (proj u) (proj v) = (ov u v : ℂ) := by
  rw [ov, Complex.normSq_eq_conj_mul_self]
  change pairC (proj u) (proj v) = star (ip u v) * ip u v
  simp only [pairC,proj,ip,Fin.sum_univ_three,star_mul,star_star,star_add]
  ring

theorem pair_left (a : Spec) (U B : Mat) :
    pairC (sp a U) B = ∑ k, (a k : ℂ) * pairC (proj (U k)) B := by
  simp only [pairC, sp, Fin.sum_univ_three]
  ring

theorem pair_right (b : Spec) (W A : Mat) :
    pairC A (sp b W) = ∑ k, (b k : ℂ) * pairC A (proj (W k)) := by
  simp only [pairC,sp,Fin.sum_univ_three,star_add,star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

theorem pair_sp (a b : Spec) (U W : Mat) :
    (pairC (sp a U) (sp b W)).re = mass a b (weights U W) := by
  rw [pair_left]
  simp_rw [pair_right,proj_pair]
  simp only [mass, weights, Fin.sum_univ_three, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
  ring

theorem sqN_pair (A : Mat) : sqN A = (pairC A A).re := by
  simp only [sqN,sq,Pi.zero_apply,sub_zero,pairC,Complex.star_def,Complex.mul_conj,Fin.sum_univ_three,
    Complex.add_re,Complex.ofReal_re]

theorem sq_formula (A B : Mat) : sq A B = sqN A + sqN B - 2*(pairC A B).re := by
  simp only [sq,sqN,Pi.zero_apply,sub_zero,Complex.normSq_sub,pairC,Complex.star_def,Fin.sum_univ_three,
    Complex.add_re]
  ring

theorem energy_self {a : Spec} {U : Mat} (hu : Frame U) :
    mass a a (weights U U) = energy a := by
  simp [mass, weights, energy, ov_frame hu, Fin.sum_univ_three]
  ring

theorem sp_norm (a : Spec) {U : Mat} (hu : Frame U) :
    sqN (sp a U) = energy a := by rw [sqN_pair,pair_sp,energy_self hu]

theorem sp_dist (a b : Spec) {U W : Mat} (hu : Frame U) (hw : Frame W) :
    sq (sp a U) (sp b W) = wDist a b (weights U W) := by
  rw [sq_formula,sp_norm a hu,sp_norm b hw,pair_sp,wDist]

theorem frame_rev {U : Mat} (hu : Frame U) : Frame (fun i => U (rev i)) := by
  constructor
  · intro i j
    rw [hu.1]
    have eq : rev i = rev j ↔ i = j := by
      constructor
      · intro h
        have := congrArg rev h
        simpa [rev_rev] using this
      · exact congrArg rev
    simp [eq]
  · intro i j
    have e := hu.2 i j
    simp only [ip, Fin.sum_univ_three,rev0,rev1,rev2] at e ⊢
    calc
      _ = ip (fun k => U k i) (fun k => U k j) := by simp only [ip,Fin.sum_univ_three]; ring
      _ = _ := hu.2 i j

theorem rev_mass (a b : Spec) {U : Mat} (hu : Frame U) :
    mass a b (weights U (fun i => U (rev i))) = revMass a b := by
  simp [mass,weights,revMass, Fin.sum_univ_three, ov_frame hu, rev0,rev1,rev2]

theorem sp_revDist (a b : Spec) {U : Mat} (hu : Frame U) :
    sq (sp a U) (sp b (fun i => U (rev i))) = revD a b := by
  rw [sp_dist a b hu (frame_rev hu),wDist,rev_mass a b hu,revD]

theorem sp_herm (a : Spec) (U : Mat) : Hermitian (sp a U) := by
  intro i j
  simp only [sp,proj,star_sum,star_mul,Complex.star_def,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Complex.conj_conj]
  ring

theorem sp_trace (a : Spec) {U : Mat} (hu : Frame U) (ha : Sorted a) :
    Traceless (sp a U) := by
  unfold Traceless sp
  simp_rw [proj]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have e : ∀ k, ∑ i, U k i * star (U k i) = 1 := by
    intro k
    simpa [ip] using hu.1 k k
  -- Parentheses from the multiplication in sp are reassociated.
  simp only [e,mul_one]
  simpa [Fin.sum_univ_three, ← Complex.ofReal_add] using congrArg Complex.ofReal ha.2.2

theorem sp_memV (a : Spec) {U : Mat} (hu : Frame U) (ha : Sorted a) : sp a U ∈ V :=
  ⟨sp_herm a U, sp_trace a hu ha⟩

theorem sum_proj {U : Mat} (hu : Frame U) (i j : I) :
    ∑ k, proj (U k) i j = idm i j := by
  simpa [proj,ip,idm] using hu.2 i j

noncomputable def projSpec : Spec := fun i => if i = 0 then 2/3 else -1/3
theorem projSpec_sorted : Sorted projSpec := by norm_num [projSpec,Sorted,show (2:I) ≠ 0 by decide]
theorem point_sp {U : Mat} (hu : Frame U) : point (U 0) = sp projSpec U := by
  funext i j
  have e := sum_proj hu i j
  simp only [Fin.sum_univ_three] at e
  norm_num [point,sp,projSpec,Fin.sum_univ_three] at *
  push_cast
  linear_combination ((1/3 : ℂ) * e)

-- The following are standard unitary linear algebra (the middle statement is proved in Unitary.lean):
-- spectral diagonalization of a traceless Hermitian matrix; unitary similarity
-- between two orthonormal-basis realizations of one spectrum; and Gram-Schmidt.
def SpectralTheorem : Prop := ∀ A ∈ V, ∃ a : Spec, Sorted a ∧ ∃ U : Mat, Frame U ∧ A = sp a U
def UnitaryEquivalence : Prop := ∀ (a : Spec) (U W : Mat), Frame U → Frame W →
  ∃ V : Mat, Frame V ∧ uact V (sp a U) = sp a W
def ExtendUnit : Prop := ∀ u : Vec, unit u → ∃ U : Mat, Frame U ∧ U 0 = u
-- For an actual unitary basis these assertions follow from HJ 2.5.6,
-- the identity U*U=UU*=I, and Gram-Schmidt in C^3.

theorem orbit_mem (equiv : UnitaryEquivalence) {S : Set Mat} (hS : Invariant S)
    {a : Spec} {U W : Mat} (hu : Frame U) (hw : Frame W) (h : sp a U ∈ S) :
    sp a W ∈ S := by
  obtain ⟨V,hV,e⟩ := equiv a U W hu hw
  rw [← e]
  exact hS _ h _ hV

theorem sp_zero (U : Mat) : sp 0 U = 0 := by
  funext i j
  simp [sp]

theorem sp_scale (t : ℝ) (a : Spec) (U : Mat) :
    sp (fun i => t*a i) U = fun i j => (t : ℂ)*sp a U i j := by
  funext i j
  simp only [sp, Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

end Borsuk8

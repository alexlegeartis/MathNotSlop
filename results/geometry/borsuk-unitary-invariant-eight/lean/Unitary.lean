import Spectral
open scoped BigOperators
namespace Borsuk8

noncomputable def changeFrame (U W : Mat) : Mat :=
  fun k i => ∑ m, W m i*star (U m k)

theorem changeFrame_rows (U W : Mat) (k l : I) :
    ip (changeFrame U W k) (changeFrame U W l) =
      ∑ m, ∑ n, star (U m k)*U n l*ip (W m) (W n) := by
  simp only [changeFrame,ip,Fin.sum_univ_three,star_add,star_mul,star_star]
  ring

theorem changeFrame_cols (U W : Mat) (i j : I) :
    ip (fun k => changeFrame U W k i) (fun k => changeFrame U W k j) =
      ∑ m, ∑ n, W m i*star (W n j)*ip (U n) (U m) := by
  simp only [changeFrame,ip,Fin.sum_univ_three,star_add,star_mul,star_star]
  ring

theorem changeFrame_frame {U W : Mat} (hu : Frame U) (hw : Frame W) :
    Frame (changeFrame U W) := by
  constructor
  · intro k l
    rw [changeFrame_rows]
    simp_rw [hw.1]
    simp only [Fin.sum_univ_three]
    norm_num [show (0:I)≠2 by decide,show (1:I)≠2 by decide,show (2:I)≠0 by decide,show (2:I)≠1 by decide]
    have e := hu.2 l k
    simp only [ip,Fin.sum_univ_three] at e
    rw [if_congr (show k=l ↔ l=k from eq_comm) rfl rfl,← e]
    change star (U 0 k)*U 0 l+star (U 1 k)*U 1 l+star (U 2 k)*U 2 l = _
    ring
  · intro i j
    rw [changeFrame_cols]
    simp_rw [hu.1]
    simp only [Fin.sum_univ_three]
    norm_num [show (0:I)≠2 by decide,show (1:I)≠2 by decide,show (2:I)≠0 by decide,show (2:I)≠1 by decide]
    have e := hw.2 i j
    simpa [ip,Fin.sum_univ_three] using e

noncomputable def actVec (T : Mat) (u : Vec) : Vec := fun i => ∑ k, T k i*u k

theorem changeFrame_vec {U W : Mat} (hu : Frame U) (m : I) :
    actVec (changeFrame U W) (U m) = W m := by
  funext i
  have e : actVec (changeFrame U W) (U m) i = ∑ n, W n i*ip (U m) (U n) := by
    simp only [actVec,changeFrame,ip,Fin.sum_univ_three]
    ring
  rw [e]
  simp_rw [hu.1]
  fin_cases m
  · norm_num [Fin.sum_univ_three,show (0:I)≠2 by decide]
  · norm_num [Fin.sum_univ_three,show (1:I)≠2 by decide]
  · change (∑ n : I,W n i*(if (2:I)=n then 1 else 0))=W 2 i
    norm_num [Fin.sum_univ_three,show (2:I)≠0 by decide,show (2:I)≠1 by decide]

theorem act_sp (T : Mat) (a : Spec) (U : Mat) :
    uact T (sp a U) = sp a (fun m => actVec T (U m)) := by
  funext i j
  simp only [uact,sp,proj,actVec,Fin.sum_univ_three,star_add,star_mul]
  ring

theorem unitary_equivalence : UnitaryEquivalence := by
  intro a U W hu hw
  refine ⟨changeFrame U W,changeFrame_frame hu hw,?_⟩
  rw [act_sp]
  simp_rw [changeFrame_vec hu]

end Borsuk8

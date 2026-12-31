import Supremum
import Mathlib.Analysis.InnerProductSpace.l2Space
namespace BBN
open Matrix
open scoped RealInnerProductSpace

abbrev L2 := lp (fun _ : ℕ=>ℝ) 2

noncomputable def l2Vec (n : ℕ) : L2 := lp.single 2 n 1

theorem l2Vec_orthonormal (d : Nat) : Orthonormal ℝ (fun i : Fin d=>l2Vec i.val) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  simp [l2Vec,lp.inner_single_left,lp.single_apply,Pi.single_apply,Fin.val_inj,eq_comm]

noncomputable def finiteToL2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : E→ₗᵢ[ℝ]L2 := by
  let b := stdOrthonormalBasis ℝ E
  let m := Module.finrank ℝ E
  let u : Fin m→L2 := fun i=>l2Vec i.val
  let A : E→ₗ[ℝ]L2 := b.toBasis.constr ℝ u
  have H : A ∘ b.toBasis=u := by
    funext i
    exact b.toBasis.constr_basis ℝ u i
  exact A.isometryOfOrthonormal b.orthonormal (by rw [H]; exact l2Vec_orthonormal m)

theorem volume_linearIsometry {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E→ₗᵢ[ℝ]F)
    {d : Nat} (p : Fin (d+1)→E) :
    volume (A ∘ p)=volume p := by
  apply volume_eq_of_gram_eq
  ext i j
  simp only [Matrix.gram_apply,edges,Function.comp_apply,←map_sub,A.inner_map_map]

variable {Y : Type*} [PseudoMetricSpace Y]

noncomputable def L2Values (d : Nat) (s : Fin (d+1)→Y) : Set ℝ :=
    {v | ∃ f : Y→L2, Contract f ∧ v=volume (f ∘ s)}

noncomputable def L2AV (d : Nat) (s : Fin (d+1)→Y) : ℝ := sSup (L2Values d s)

theorem L2Values_eq (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) :
    L2Values d s=ambientValues d s := by
  apply Set.Subset.antisymm
  · rintro v ⟨f,hf,rfl⟩
    obtain ⟨g,hg,he⟩ := contract_reduce d hd f hf s
    exact ⟨g,hg,he.symm⟩
  · rintro v ⟨f,hf,rfl⟩
    let A := finiteToL2 (ED d)
    refine ⟨A ∘ f,?_ ,?_⟩
    · intro x y
      simpa [Function.comp_apply,A.isometry.dist_eq] using hf x y
    · exact (volume_linearIsometry A (f ∘ s)).symm

theorem L2AV_eq (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) :
    L2AV d s=AV d s := by unfold L2AV AV; rw [L2Values_eq d hd]

theorem IV_eq_L2_range {d : Nat} (hd : 0<d) (s : Fin (d+1)→Y) :
    IV d s=L2AV d (fun i=> (⟨s i,⟨i,rfl⟩⟩ : Set.range s)) := by
  rw [L2AV_eq d hd]
  exact IV_eq_AV_range hd s

#print axioms finiteToL2
#print axioms L2AV_eq
#print axioms IV_eq_L2_range
end BBN

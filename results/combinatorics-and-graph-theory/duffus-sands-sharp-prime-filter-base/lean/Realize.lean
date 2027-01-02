import Lattice
noncomputable section
open Finset
open scoped Classical
namespace DS
variable {α β : Type*} [Fintype α] [PartialOrder α] [Fintype β] [PartialOrder β]
lemma isoDown (e : α ≃o β) {I : Finset α} (h : I ∈ ideals α) :
    I.image e ∈ ideals β := by
  apply mem_ideals.mpr
  intro x hx y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨e.symm y,mem_ideals.mp h z hz _ (by
    simpa using e.symm.monotone hy),e.apply_symm_apply _⟩
lemma isoInv (e : α ≃o β) (I : Finset α) : (I.image e).image e.symm = I := by
  ext x
  simp [image_image, Function.comp_def]
lemma isoCount (e : α ≃o β) : countI α = countI β := by
  unfold countI
  exact card_bij' (fun I _ => I.image e) (fun J _ => J.image e.symm)
    (fun _ h => isoDown e h) (fun _ h => isoDown e.symm h)
    (fun I _ => isoInv e I) (fun J _ => isoInv e.symm J)
lemma isoUp (e : α ≃o β) (a : α) : up a = up (e a) := by
  unfold up
  refine card_bij' (fun I _ => I.image e) (fun J _ => J.image e.symm) ?_ ?_
    (fun I _ => isoInv e I) (fun J _ => isoInv e.symm J)
  · intro I h
    obtain ⟨hi,ha⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨isoDown e hi,mem_image.mpr ⟨a,ha,rfl⟩⟩
  · intro J h
    obtain ⟨hj,ha⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨isoDown e.symm hj,mem_image.mpr ⟨e a,ha,e.symm_apply_apply _⟩⟩
lemma score_equiv (q : ℝ) (e : α ≃o β) : score q α = score q β := by
  unfold score
  refine Fintype.sum_equiv e.toEquiv _ _ ?_
  intro a
  change q ^ delta a = q ^ delta (e a)
  rw [delta,delta,isoCount e,isoUp e]
end DS

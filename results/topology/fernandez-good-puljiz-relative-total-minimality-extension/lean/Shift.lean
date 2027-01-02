import Origins
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Clopen
open Set TopologicalSpace Topology Function
namespace FGP
noncomputable section
abbrev Seq (K : Type*) := ℤ→A K
variable {K : Type*} [TopologicalSpace K]
def rot (h : ℤ) (y : Seq K) : Seq K := fun j=>y (j+h)
lemma rot_zero (y : Seq K) : rot 0 y=y := by funext j; simp [rot]
lemma rot_add (h k : ℤ) (y : Seq K) : rot h (rot k y)=rot (h+k) y := by funext j; simp [rot,add_assoc]
lemma continuous_rot (h : ℤ) : Continuous (rot h : Seq K→Seq K) := continuous_pi fun j=>continuous_apply (j+h)
lemma marker_clopen : IsClopen ({mark} : Set (A K)) := by
  have E : range (Sum.inr : Unit→A K)=({mark} : Set (A K)) := by
    ext x; cases x with
    | inl x => simp [mark]
    | inr x => cases x; simp [mark]
  rw [← E]; exact isClopen_range_inr
variable (f : K→K) (d : ℕ→K)
def OrbitSet : Set (Seq K) := range fun h : ℤ=>rot h (z f d)
def orbitClosure : Set (Seq K) := closure (OrbitSet f d)
abbrev Y := ↥(orbitClosure f d)
def orb (h : ℤ) : Y f d := ⟨rot h (z f d),subset_closure (mem_range_self h)⟩
lemma orb_dense : DenseRange (orb f d) := by
  apply Subtype.dense_iff.mpr
  rw [← Set.range_comp]
  exact subset_rfl
lemma rot_mem (h : ℤ) {y : Seq K} (hy : y∈orbitClosure f d) : rot h y∈orbitClosure f d := by
  apply closure_minimal (s:=OrbitSet f d) (t:=(rot h) ⁻¹' orbitClosure f d) _ (isClosed_closure.preimage (continuous_rot h)) hy
  rintro _ ⟨k,rfl⟩
  exact subset_closure (show rot h (rot k (z f d))∈OrbitSet f d from ⟨h+k,(rot_add h k _).symm⟩)
def sys : Y f d ≃ₜ Y f d where
  toFun y := ⟨rot 1 y.val,rot_mem f d 1 y.property⟩
  invFun y := ⟨rot (-1) y.val,rot_mem f d (-1) y.property⟩
  left_inv y := by apply Subtype.ext; simp [rot_add,rot_zero]
  right_inv y := by apply Subtype.ext; simp [rot_add,rot_zero]
  continuous_toFun := ((continuous_rot 1).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_rot (-1)).comp continuous_subtype_val).subtype_mk _
def B : Set (Y f d) := {y | ∀ j : ℤ, y.val j≠mark}
lemma B_iff (y : Y f d) : y∈B f d ↔ ∀ j, y.val j≠mark := Iff.rfl
lemma B_closed : IsClosed (B f d) := by
  have E : B f d=⋂ j : ℤ, (fun y : Y f d=>y.val j) ⁻¹' ({mark} : Set (A K))ᶜ := by ext y; simp [B]
  rw [E]; exact isClosed_iInter (fun j=> (marker_clopen (K:=K)).isOpen.isClosed_compl.preimage ((continuous_apply j).comp continuous_subtype_val))
lemma B_preserve (y : Y f d) : sys f d y∈B f d ↔ y∈B f d := by
  change (∀ j : ℤ, y.val (j+1)≠mark) ↔ ∀ j : ℤ,y.val j≠mark
  constructor
  · intro h j; simpa using h (j-1)
  · intro h j; exact h (j+1)
lemma orb_external (h : ℤ) : orb f d h∉B f d := by
  intro H
  have J := H (-h)
  change z f d (-h+h)≠mark at J
  rw [neg_add_cancel,z_mark] at J; exact J rfl
lemma B_thin : interior (B f d)=∅ := by
  apply interior_eq_empty_iff_dense_compl.mpr
  exact (orb_dense f d).mono (by rintro _ ⟨h,rfl⟩; exact orb_external f d h)
lemma Y_nonempty : Nonempty (Y f d) := ⟨orb f d 0⟩
variable [CompactSpace K] [T2Space K]
lemma Y_compact : CompactSpace (Y f d) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
lemma closed_allowed (hf : Continuous f) : IsClosed {p : A K × A K | allowed f p.1 p.2} := by
  have E : {p : A K×A K | allowed f p.1 p.2} =
      range (fun x : K => (Sum.inl x,Sum.inl (f x))) ∪ (({mark} : Set (A K)) ×ˢ univ) ∪ (univ ×ˢ {mark}) := by
    ext p; rcases p with ⟨a,b⟩; cases a <;> cases b <;> simp [allowed,mark]
  rw [E]
  exact ((isCompact_range (continuous_inl.prodMk (continuous_inl.comp hf))).isClosed.union (isClosed_singleton.prod isClosed_univ)).union (isClosed_univ.prod isClosed_singleton)
lemma allowedY (hf : Continuous f) (y : Y f d) (j : ℤ) : allowed f (y.val j) (y.val (j+1)) := by
  let T : Set (Seq K) := (fun x =>(x j,x (j+1))) ⁻¹' {p : A K×A K | allowed f p.1 p.2}
  have hT : IsClosed T := (closed_allowed f hf).preimage ((continuous_apply j).prodMk (continuous_apply (j+1)))
  apply closure_minimal (s:=OrbitSet f d) (t:=T) _ hT y.property
  rintro _ ⟨h,rfl⟩
  change allowed f (z f d (j+h)) (z f d (j+1+h))
  rw [show j+1+h=j+h+1 by omega]
  exact z_allowed f d _
variable [SecondCountableTopology K] [TotallyDisconnectedSpace K]
lemma Y_metrizable : MetrizableSpace (Y f d) := by
  haveI : CompactSpace (Y f d) := Y_compact f d
  infer_instance
lemma Y_zd : ZD (Y f d) := by
  haveI : CompactSpace (Y f d) := Y_compact f d
  exact isTopologicalBasis_isClopen
end
end FGP

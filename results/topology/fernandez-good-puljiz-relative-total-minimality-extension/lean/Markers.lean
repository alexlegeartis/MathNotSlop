import Histories
open Set TopologicalSpace Topology Function
namespace FGP
noncomputable section
variable {K : Type*} [TopologicalSpace K] [T2Space K] (f : K→K) (d : ℕ→K)
lemma occurs_closed (w : Word K) (h : ℤ) : IsClosed {y : Seq K | Occurs w y h} := by
  have E : {y : Seq K | Occurs w y h} = ⋂ k : Fin w.length, {y : Seq K | y (h+k.val)=w[k.val]} := by
    ext y; rw [mem_iInter]; constructor
    · intro hy k; exact hy k.val k.isLt
    · intro hy k hk; exact hy ⟨k,hk⟩
  rw [E]
  exact isClosed_iInter fun k=>isClosed_eq (continuous_apply (h+k.val)) continuous_const
lemma marker_occurs (y : Y f d) (j : ℤ) (hj : y.val j=mark) (n : ℕ) :
    ∃ h : ℤ, Occurs (stages f d n).w y.val h := by
  let T : Set (Seq K) := (fun x=>x j) ⁻¹' ({mark} : Set (A K))ᶜ ∪
    ⋃ k : Fin (stages f d n).w.length, {x | Occurs (stages f d n).w x (j-(k.val:ℤ))}
  have hT : IsClosed T := ((marker_clopen (K:=K)).isOpen.isClosed_compl.preimage (continuous_apply j)).union
    (isClosed_iUnion_of_finite fun k=>occurs_closed (stages f d n).w (j-k.val))
  have hs : OrbitSet f d⊆T := by
    rintro _ ⟨a,rfl⟩
    by_cases h : z f d (j+a)=mark
    · obtain ⟨k,hk⟩ := z_origin f d n h
      refine Or.inr (mem_iUnion.mpr ⟨k,?_⟩)
      intro l hl
      change z f d (j-(k.val:ℤ)+l+a)=_
      rw [show j-(k.val:ℤ)+l+a=j+a-(k.val:ℤ)+l by omega]
      exact hk l hl
    · exact Or.inl h
  have hy : y.val∈T := closure_minimal hs hT y.property
  rcases hy with hbad|hgood
  · exact (hbad hj).elim
  · obtain ⟨k,hk⟩ := mem_iUnion.mp hgood
    exact ⟨j-k.val,hk⟩
lemma external_occurs (y : Y f d) (hy : y∉B f d) (n : ℕ) : ∃ h : ℤ, Occurs (stages f d n).w y.val h := by
  change ¬∀ j : ℤ, y.val j≠mark at hy
  push_neg at hy
  obtain ⟨j,hj⟩ := hy
  exact marker_occurs f d y j hj n
def rotY (h : ℤ) (y : Y f d) : Y f d := ⟨rot h y.val,rot_mem f d h y.property⟩
lemma rotY_zero (y : Y f d) : rotY f d 0 y=y := Subtype.ext (rot_zero _)
lemma rotY_add (h k : ℤ) (y : Y f d) : rotY f d h (rotY f d k y)=rotY f d (h+k) y := Subtype.ext (rot_add _ _ _)
lemma rotY_full (y : Y f d) : FullOrbit (sys f d) (fun j=>rotY f d j y) := by
  intro j; change rotY f d 1 (rotY f d j y)=rotY f d (j+1) y
  rw [rotY_add,add_comm]
lemma full_unique {X : Type*} {F : X→X} (hi : Function.Injective F) {u v : ℤ→X}
    (hu : FullOrbit F u) (hv : FullOrbit F v) (h : u 0=v 0) : ∀ j,u j=v j := by
  intro j; induction j using Int.induction_on with
  | zero=>exact h
  | succ n ih=> rw [← hu,← hv,ih]
  | pred n ih=>
    apply hi
    rw [hu,hv]
    simpa using ih
lemma full_eq_rot (u : ℤ→Y f d) (hu : FullOrbit (sys f d) u) (j : ℤ) : u j=rotY f d j (u 0) :=
  full_unique (sys f d).injective hu (rotY_full f d (u 0)) (rotY_zero f d _).symm j
lemma stage_window (I : Finset ℤ) (a : ℤ) (m : ℕ) :
    ∃ n≥m, inside f d n a ∧ ∀ j∈I, inside f d n (j+a) := by
  obtain ⟨N,hN⟩ := window_bound I
  let n := m+a.natAbs+N+1
  have H := left_bound f d n; have J := right_bound f d n
  refine ⟨n,by dsimp [n]; omega,⟨by dsimp [n] at H ⊢; omega,by dsimp [n] at J ⊢; omega⟩,?_⟩
  intro j hj; have h := hN j hj
  exact ⟨by dsimp [n] at H ⊢; omega,by dsimp [n] at J ⊢; omega⟩
end
end FGP

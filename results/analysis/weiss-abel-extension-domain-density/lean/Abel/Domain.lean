import Abel.Observation

/-!
# The generator domain and the topology of the Abel extension

We construct the resolvent into the graph from the usual bounded inverse on X.
The default subspace topology inherited from X is generally too weak.
-/

noncomputable section
open Set Filter Topology

namespace Abel.C0

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : C0 X)

lemma mem_generator {x : X} :
    x ∈ Set.range S.j ↔ ∃ y, HasDerivWithinAt (fun t => S.T t x) y (Ici 0) 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨S.A z, z.property⟩
  · rintro ⟨y, hy⟩
    exact ⟨⟨(x,y), hy⟩, rfl⟩

/-- A bounded inverse on the state space, specified on both sides. -/
def InResolvent (s : ℝ) : Prop :=
  ∃ B : X →L[ℝ] X,
    (∀ x, HasDerivWithinAt (fun t => S.T t (B x)) (s • B x - x) (Ici 0) 0) ∧
    ∀ x y, HasDerivWithinAt (fun t => S.T t x) y (Ici 0) 0 → B (s • x - y) = x

/-- The graph coordinate is forced by the resolvent equation. Below the cutoff
we extend the family constantly, which affects neither the limit nor the norm. -/
def ofResolvent {a : ℝ} (hρ : ∀ s, a ≤ s → S.InResolvent s) : S.Ray a := by
  let h (s : ℝ) := hρ (max s a) (le_max_right s a)
  let B (s : ℝ) := (h s).choose
  let R (s : ℝ) : X →L[ℝ] S.graph :=
    ((B s).prod (max s a • B s - ContinuousLinearMap.id ℝ X)).codRestrict S.graph
      ((h s).choose_spec.1)
  refine ⟨R, ?_, ?_⟩
  · intro s hs x
    change s • B s x - (max s a • B s x - x) = x
    rw [max_eq_left hs, sub_sub_cancel]
  · intro s hs z
    have he : B s (s • S.j z - S.A z) = S.j z := by
      have h' := (h s).choose_spec.2 (S.j z) (S.A z) z.property
      change B s (max s a • S.j z - S.A z) = S.j z at h'
      rwa [max_eq_left hs] at h'
    apply Subtype.ext
    apply Prod.ext
    · exact he
    · change max s a • B s (s • S.j z - S.A z) - (s • S.j z - S.A z) = S.A z
      rw [he, max_eq_left hs, sub_sub_cancel]

namespace Ray

variable {S} {a : ℝ} (P : S.Ray a) (C : S.graph →L[ℝ] Y) [CompleteSpace X]

lemma F_le (x : P.domain C) {s : ℝ} (hs : a ≤ s) :
    ‖P.F C s x.val‖ ≤ sSup ((fun t => ‖P.F C t x.val‖) '' Ici a) :=
  le_csSup (P.bounded C x.property) ⟨s, hs, rfl⟩

/-- Use (5.9) itself to give the distance, including the sum of the two terms. -/
def groupNorm : AddGroupNorm (P.domain C) where
  toFun x := P.abelNorm C x.val
  map_zero' := by
    simp [abelNorm, Set.nonempty_Ici]
  add_le' := by
    intro x y
    simp only [abelNorm, Submodule.coe_add]
    rw [add_add_add_comm ‖x.val‖ _ ‖y.val‖]
    apply add_le_add (norm_add_le _ _)
    apply csSup_le (nonempty_Ici.image _)
    rintro _ ⟨s, hs, rfl⟩
    simp only [map_add]
    exact (norm_add_le _ _).trans (add_le_add (P.F_le C x hs) (P.F_le C y hs))
  neg' := by
    intro x
    simp [abelNorm]
  eq_zero_of_map_eq_zero' := by
    intro x hx
    apply Subtype.ext
    change x.val = 0
    apply norm_le_zero_iff.mp
    have h := (norm_nonneg _).trans (P.F_le C x (s := a) le_rfl)
    unfold abelNorm at hx
    linarith only [h, hx]

/-- A separate type keeps the inherited state-space topology out of the density claim. -/
def Space := ↥(P.domain C)

instance : NormedAddCommGroup (P.Space C) := (P.groupNorm C).toNormedAddCommGroup

def vector (x : P.Space C) : X := (show P.domain C from x).val

omit [CompleteSpace X] in
lemma vector_mem (x : P.Space C) : P.vector C x ∈ P.domain C :=
  (show P.domain C from x).property

/-- The inclusion of the generator domain into the strong Abel domain. -/
def embed (z : S.graph) : P.Space C :=
  (⟨S.j z, P.inclusion C (mem_range_self z)⟩ : P.domain C)

/-- This identity records exactly which metric the density theorem uses. -/
theorem dist_eq (x y : P.Space C) :
    dist x y = P.abelNorm C (P.vector C x - P.vector C y) := by
  rw [dist_eq_norm]
  rfl

end Ray
end Abel.C0

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
namespace CornerPeeling
open scoped symmDiff
open Finset
variable {α:Type} [Fintype α] [DecidableEq α]
abbrev Concept (α:Type) := Finset α
abbrev Class (α:Type) := Finset (Concept α)

def flip (v:Concept α) (i:α) : Concept α := v ∆ {i}
def cube (v D:Concept α) : Class α := D.powerset.image (fun R=>v ∆ R)
def CubeIn (C:Class α) (v D:Concept α) : Prop := cube v D ⊆ C
instance (C:Class α) (v D:Concept α) : Decidable (CubeIn C v D) := inferInstanceAs (Decidable (cube v D ⊆ C))

lemma mem_cube {v D w:Concept α} : w∈cube v D ↔ v ∆ w ⊆ D := by
  rw [cube,mem_image]
  constructor
  · rintro ⟨R,hR,rfl⟩
    simpa [symmDiff_symmDiff_cancel_left] using mem_powerset.mp hR
  · intro h
    exact ⟨v ∆ w,mem_powerset.mpr h,by simp [symmDiff_symmDiff_cancel_left]⟩

/-- This is exactly the coordinate face fixing all coordinates outside D. -/
lemma cube_face {v D w:Concept α} : w∈cube v D ↔
    ∀ i:α, i∉D → (i∈v ↔ i∈w) := by
  rw [mem_cube]
  constructor
  · intro h i hi
    constructor
    · intro hv
      by_contra hw
      exact hi (h (mem_symmDiff.mpr (Or.inl ⟨hv,hw⟩)))
    · intro hw
      by_contra hv
      exact hi (h (mem_symmDiff.mpr (Or.inr ⟨hw,hv⟩)))
  · intro h i hi
    by_contra hn
    rcases mem_symmDiff.mp hi with h₁|h₂
    · exact h₁.2 ((h i hn).1 h₁.1)
    · exact h₂.2 ((h i hn).2 h₂.1)

lemma flip_cube (v D:Concept α) (i:α) : flip v i ∈ cube v D ↔ i∈D := by
  simp [flip,mem_cube,symmDiff_symmDiff_cancel_left]
lemma self_cube (v D:Concept α) : v∈cube v D := by simp [mem_cube]
lemma cube_mono (v:Concept α) {D E:Concept α} (h:D⊆E) : cube v D⊆cube v E :=
  fun _ hw => mem_cube.mpr (Subset.trans (mem_cube.mp hw) h)
lemma cube_inj (v:Concept α) : Function.Injective (cube v) := by
  intro D E he
  ext i
  rw [←flip_cube v D i,←flip_cube v E i,he]

def adjacent (v w:Concept α) : Prop := (v ∆ w).card = 1
instance (v w:Concept α) : Decidable (adjacent v w) := inferInstanceAs (Decidable ((v ∆ w).card = 1))
def neighbors (C:Class α) (v:Concept α) : Class α := C.filter (fun w=>adjacent v w)
def dirs (C:Class α) (v:Concept α) : Concept α := univ.filter (fun i=>flip v i∈C)
def degree (C:Class α) (v:Concept α) : ℕ := (neighbors C v).card

lemma adjacent_flip (v w:Concept α) : adjacent v w ↔ ∃ i:α, w=flip v i := by
  unfold adjacent
  rw [card_eq_one]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,by rw [flip,←hi,symmDiff_symmDiff_cancel_left]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,by simp [flip,symmDiff_symmDiff_cancel_left]⟩

lemma neighbors_image (C:Class α) (v:Concept α) :
    neighbors C v=(dirs C v).image (flip v) := by
  ext w
  simp only [neighbors,dirs,mem_filter,mem_image,mem_univ,true_and,adjacent_flip]
  constructor
  · rintro ⟨hw,i,rfl⟩
    exact ⟨i,hw,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hi,i,rfl⟩
lemma flip_inj (v:Concept α) : Function.Injective (flip v) := by
  intro i j h
  have he : ({i}:Concept α)={j} := symmDiff_right_injective v h
  simpa using he
lemma degree_eq_dirs (C:Class α) (v:Concept α) : degree C v=(dirs C v).card := by
  rw [degree,neighbors_image,card_image_of_injective _ (flip_inj v)]
lemma mem_dirs (C:Class α) (v:Concept α) (i:α) : i∈dirs C v ↔ flip v i∈C := by simp [dirs]

lemma cube_dirs {C:Class α} {v D:Concept α} (h:CubeIn C v D) : D⊆dirs C v := by
  intro i hi
  exact (mem_dirs _ _ _).mpr (h ((flip_cube _ _ _).mpr hi))

/-- The literal Rubinstein–Rubinstein corner criterion: a unique largest
dimensional cube through v, containing all its coordinate neighbors. -/
def Corner (C:Class α) (v:Concept α) : Prop :=
  v∈C ∧ ∃ D:Concept α, CubeIn C v D ∧
    (∀ E:Concept α, CubeIn C v E → E.card≤D.card) ∧
    (∀ E:Concept α, CubeIn C v E → E.card=D.card → E=D) ∧
    neighbors C v ⊆ cube v D

/-- Equivalent saturation criterion, used for the finite verification. -/
theorem corner_iff (C:Class α) (v:Concept α) :
    Corner C v ↔ v∈C ∧ CubeIn C v (dirs C v) := by
  constructor
  · rintro ⟨hv,D,hD,_,_,hn⟩
    have H : dirs C v ⊆ D := by
      intro i hi
      apply (flip_cube _ _ _).mp
      apply hn
      rw [neighbors_image]
      exact mem_image.mpr ⟨i,hi,rfl⟩
    exact ⟨hv,fun _ hw=>hD (cube_mono v H hw)⟩
  · rintro ⟨hv,hd⟩
    refine ⟨hv,dirs C v,hd,?_,?_,?_⟩
    · intro E he
      exact card_le_card (cube_dirs he)
    · intro E he hc
      exact eq_of_subset_of_card_le (cube_dirs he) (by rw [hc])
    · rw [neighbors_image]
      intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      exact (flip_cube _ _ _).2 hi

def MinVertex (C:Class α) (v:Concept α) : Prop :=
  v∈C ∧ ∀ w∈C, degree C v≤degree C w

def Peeling (ok:Class α→Concept α→Prop) (C:Class α) : List (Concept α) → Prop
  | [] => C=∅
  | v::vs => v∈C ∧ ok C v ∧ Peeling ok (C.erase v) vs

def CornerPeelable (C:Class α) : Prop := ∃ L,Peeling Corner C L
def MinCornerPeelable (C:Class α) : Prop := ∃ L,Peeling (fun D v=>Corner D v ∧ MinVertex D v) C L

lemma peeling_length {ok:Class α→Concept α→Prop} {C:Class α} {L:List (Concept α)}
    (h:Peeling ok C L) : L.length=C.card := by
  induction L generalizing C with
  | nil => simp [Peeling] at h; simp [h]
  | cons v L ih =>
    obtain ⟨hv,_,hr⟩:=h
    rw [List.length_cons,ih hr,card_erase_of_mem hv]
    exact Nat.sub_add_cancel (card_pos.mpr ⟨v,hv⟩)
lemma no_joint_first {C:Class α} (hne:C.Nonempty)
    (h:∀ v∈C, MinVertex C v → ¬Corner C v) : ¬MinCornerPeelable C := by
  rintro ⟨L,hl⟩
  cases L with
  | nil=>exact hne.ne_empty hl
  | cons v L=>
    obtain ⟨hv,⟨hc,hm⟩,_⟩:=hl
    exact h v hv hm hc
end CornerPeeling

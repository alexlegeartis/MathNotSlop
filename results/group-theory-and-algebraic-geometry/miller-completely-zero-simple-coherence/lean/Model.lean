import Acts

namespace Miller
universe u v
variable {M : Type u} [Monoid M]

/-- The properties of the Rees model actually used by the proof.
newTop distinguishes a genuinely adjoined identity from an identity
already in the zero-simple semigroup. All properties will be proved
for the concrete Rees matrix multiplication. -/
structure Shape (M : Type u) [Monoid M] where
  zero : M
  zero_mul : ∀ t : M,zero*t=zero
  mul_zero : ∀ t : M,t*zero=zero
  newTop : Prop
  no_top : newTop → ∀ a t : M,a≠1 → a*t≠1
  local_idemp : newTop → ∀ s : M,s≠1 →
    ∃ e : M,e≠1 ∧ e*e=e ∧ s*e=s
  reverse : ∀ a t : M, ¬(newTop ∧ a=1) → a*t≠zero →
    ∃ c : M,(a*t)*c=a
  idempotent_gen : ∀ a : M,∃ e : M,e*e=e ∧
    (∃ t : M,a*t=e) ∧ (∃ t : M,e*t=a)

variable (M) in
structure Comp (n : ℕ) [Monoid M] where
  carrier : Set (Fin n×M)
  closed : Closed (M:=M) carrier

variable {n : ℕ}
instance : CoeSort (Comp M n) (Type u) := ⟨fun F => F.carrier⟩
instance compAct (F : Comp M n) : RAct M F := subAct F.carrier F.closed

def idx {F : Comp M n} (x : F) : Fin n := x.val.1
def value {F : Comp M n} (x : F) : M := x.val.2
@[simp] theorem idx_act {F : Comp M n} (x : F) (m : M) :
    idx (x⋆m)=idx x := rfl
@[simp] theorem value_act {F : Comp M n} (x : F) (m : M) :
    value (x⋆m)=value x*m := rfl
theorem comp_ext {F : Comp M n} {a b : F}
    (hi : idx a=idx b) (hv : value a=value b) : a=b :=
  Subtype.ext (Prod.ext hi hv)

def whole (M : Type u) [Monoid M] (n : ℕ) : Comp M n :=
  ⟨Set.univ,fun _ _ _ => Set.mem_univ _⟩

def top (S : Shape M) {F : Comp M n} (x : F) : Prop :=
  S.newTop ∧ value x=1

noncomputable def topIndices (F : Comp M n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => (i,(1:M))∈F.carrier)

theorem mem_topIndices (F : Comp M n) (i : Fin n) :
    i∈topIndices F ↔ (i,(1:M))∈F.carrier := by
  classical
  simp [topIndices]

/-- Replacing F by the range of an equivariant idempotent endomorphism. -/
def imageComp (F : Comp M n) (q : F→F) (hq : Hom (M:=M) q) : Comp M n where
  carrier := Set.range (fun x : F => (q x).val)
  closed := by
    rintro a ⟨x,rfl⟩ m
    exact ⟨x⋆m,congrArg Subtype.val (hq x m)⟩

def rangeQ {F : Comp M n} (q : F→F) (hq : Hom (M:=M) q) :
    F→imageComp F q hq := fun x => ⟨(q x).val,⟨x,rfl⟩⟩

noncomputable def rangeJ {F : Comp M n} (q : F→F) (hq : Hom (M:=M) q) :
    imageComp F q hq→F := fun x => ⟨x.val,by
      obtain ⟨y,hy⟩ := x.property
      rw [← hy]
      exact (q y).property⟩

theorem rangeQ_hom {F : Comp M n} (q : F→F) (hq : Hom (M:=M) q) :
    Hom (M:=M) (rangeQ q hq) := by
  intro x m
  apply Subtype.ext
  change (q (x⋆m)).val=(q x⋆m).val
  exact congrArg (fun z : F => z.val) (hq x m)

theorem rangeJ_hom {F : Comp M n} (q : F→F) (hq : Hom (M:=M) q) :
    Hom (M:=M) (rangeJ q hq) := by intro x m; rfl

theorem rangeJQ {F : Comp M n} (q : F→F) (hq : Hom (M:=M) q) (x : F) :
    rangeJ q hq (rangeQ q hq x)=q x := rfl

theorem rangeQJ {F : Comp M n} (q : F→F) (hq : Hom (M:=M) q)
    (hid : ∀ x,q (q x)=q x) (x : imageComp F q hq) :
    rangeQ q hq (rangeJ q hq x)=x := by
  obtain ⟨y,hy⟩ := x.property
  have H : rangeJ q hq x=q y := Subtype.ext hy.symm
  apply Subtype.ext
  change (q (rangeJ q hq x)).val=x.val
  rw [H,hid]
  exact hy

theorem image_subset (F : Comp M n) (q : F→F) (hq : Hom (M:=M) q) :
    (imageComp F q hq).carrier⊆F.carrier := by
  rintro a ⟨x,rfl⟩
  exact (q x).property

theorem top_count_less (F : Comp M n) (q : F→F) (hq : Hom (M:=M) q)
    (i : Fin n) (hi : (i,(1:M))∈F.carrier)
    (hmiss : ∀ x : F,(q x).val≠(i,1)) :
    (topIndices (imageComp F q hq)).card < (topIndices F).card := by
  classical
  apply Finset.card_lt_card
  have hsub : topIndices (imageComp F q hq) ⊆ topIndices F :=
    fun k hk => (mem_topIndices F k).mpr
      (image_subset F q hq ((mem_topIndices _ k).mp hk))
  have hi' : i∈topIndices F := (mem_topIndices _ _).mpr hi
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro heq
  have H : (i,(1:M))∈(imageComp F q hq).carrier :=
    (mem_topIndices _ _).mp (heq.symm ▸ hi')
  obtain ⟨x,hx⟩ := H
  exact hmiss x hx

end Miller

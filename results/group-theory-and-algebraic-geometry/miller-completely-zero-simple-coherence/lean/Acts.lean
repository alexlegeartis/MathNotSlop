import Mathlib.Algebra.Group.Defs
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.EquivFin

namespace Miller
universe u v w z

/-- Ordinary unital associative right act, with the multiplication order
in the source. Empty acts, if permitted, are included. -/
class RAct (M : Type u) (A : Type v) [Monoid M] where
  act : A → M → A
  act_one : ∀ a, act a 1=a
  act_mul : ∀ a s t, act (act a s) t=act a (s*t)

infixl:73 " ⋆ " => RAct.act

variable {M : Type u} [Monoid M] {A : Type v} {B : Type w} {C : Type z}
variable [RAct M A] [RAct M B] [RAct M C]

@[simp] theorem act_one (a : A) : a ⋆ (1:M)=a := RAct.act_one _
theorem act_mul (a : A) (s t : M) : (a⋆s)⋆t=a⋆(s*t) := RAct.act_mul _ _ _

instance freeAct (ι : Type v) : RAct M (ι×M) where
  act x m := (x.1,x.2*m)
  act_one := by rintro ⟨i,m⟩; simp
  act_mul := by rintro ⟨i,a⟩ s t; simp [mul_assoc]

def Hom (f : A→B) : Prop := ∀ a (m:M), f (a⋆m)=f a⋆m

theorem hom_comp {f : A→B} {g : B→C} (hf : Hom (M:=M) f) (hg : Hom (M:=M) g) :
    Hom (M:=M) (g∘f) := by
  intro a m
  change g (f (a⋆m)) = g (f a)⋆m
  rw [hf,hg]

def Closed (U : Set A) : Prop := ∀ a∈U, ∀ m : M,a⋆m∈U

@[instance_reducible] def subAct (U : Set A) (hU : Closed (M:=M) U) : RAct M U where
  act a m := ⟨a.val⋆m,hU a.val a.property m⟩
  act_one a := Subtype.ext (act_one a.val)
  act_mul a s t := Subtype.ext (act_mul a.val s t)

def Edge (R : Set (A×A)) (x y : A) : Prop :=
  ∃ a b : A, ∃ t : M, (a,b)∈R ∧ x=a⋆t ∧ y=b⋆t

def Gen (R : Set (A×A)) : A→A→Prop := Relation.EqvGen (Edge (M:=M) R)

theorem gen_refl (R : Set (A×A)) (x : A) : Gen (M:=M) R x x := .refl x
theorem gen_symm {R : Set (A×A)} {x y : A} (h : Gen (M:=M) R x y) :
    Gen (M:=M) R y x := .symm _ _ h
theorem gen_trans {R : Set (A×A)} {x y z : A} (h : Gen (M:=M) R x y)
    (h' : Gen (M:=M) R y z) : Gen (M:=M) R x z := .trans _ _ _ h h'

theorem gen_rel {R : Set (A×A)} {x y : A} (h : (x,y)∈R) :
    Gen (M:=M) R x y :=
  .rel _ _ ⟨x,y,1,h,(act_one x).symm,(act_one y).symm⟩

theorem gen_act {R : Set (A×A)} {x y : A} (h : Gen (M:=M) R x y) (m : M) :
    Gen (M:=M) R (x⋆m) (y⋆m) := by
  induction h with
  | rel x y h =>
      obtain ⟨a,b,t,hr,rfl,rfl⟩ := h
      exact .rel _ _ ⟨a,b,t*m,hr,act_mul _ _ _,act_mul _ _ _⟩
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem gen_map {R : Set (A×A)} {S : Set (B×B)} {x y : A}
    (h : Gen (M:=M) R x y) (f : A→B) (hf : Hom (M:=M) f)
    (hr : ∀ a b, (a,b)∈R → Gen (M:=M) S (f a) (f b)) :
    Gen (M:=M) S (f x) (f y) := by
  induction h with
  | rel x y h =>
      obtain ⟨a,b,t,hab,rfl,rfl⟩ := h
      rw [hf,hf]
      exact gen_act (hr a b hab) t
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem gen_sound {R : Set (A×A)} {x y : A}
    (h : Gen (M:=M) R x y) (f : A→B) (hf : Hom (M:=M) f)
    (hr : ∀ a b, (a,b)∈R → f a=f b) : f x=f y := by
  induction h with
  | rel x y h =>
      obtain ⟨a,b,t,hab,rfl,rfl⟩ := h
      rw [hf,hf,hr a b hab]
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem gen_preserves {R : Set (A×A)} {x y : A} (h : Gen (M:=M) R x y)
    (P : A→Prop) (hp : ∀ a b, Edge (M:=M) R a b → (P a ↔ P b)) : P x↔P y := by
  induction h with
  | rel x y h => exact hp x y h
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def PresentedBy (R : Set (A×A)) (f : A→B) : Prop :=
  R.Finite ∧ Hom (M:=M) f ∧ Function.Surjective f ∧
  ∀ x y, f x=f y ↔ Gen (M:=M) R x y

/-- Equivalent to a quotient of a finite free act by finitely many
relations, expressed directly as a surjective hom with generated kernel. -/
def FP (M : Type u) [Monoid M] (B : Type v) [RAct M B] : Prop :=
  ∃ n : ℕ, ∃ R : Set ((Fin n×M)×(Fin n×M)), ∃ f : Fin n×M→B,
    PresentedBy (M:=M) R f

-- The finite generation definition below uses exactly the usual finite
-- list of orbit generators, without any condition on M.
def FGenerated (M : Type u) [Monoid M] (A : Type v) [RAct M A] : Prop :=
  ∃ n : ℕ, ∃ g : Fin n→A, ∀ a : A, ∃ i : Fin n, ∃ m : M, g i⋆m=a

def RightCoherent (M : Type u) [Monoid M] : Prop :=
  ∀ (A : Type v) [RAct M A], FP M A →
  ∀ (U : Set A) (hU : Closed (M:=M) U),
    @FGenerated M _ U (subAct U hU) → @FP M _ U (subAct U hU)

/-- Transfer a finite presentation along an equivariant retraction whose
fibers lie in the old presented congruence. -/
theorem transfer {R : Set (A×A)} {f : A→C} (h : PresentedBy (M:=M) R f)
    (q : A→B) (j : B→A) (hq : Hom (M:=M) q) (hj : Hom (M:=M) j)
    (hjq : ∀ a, f (j (q a))=f a) (hqj : ∀ b,q (j b)=b) :
    PresentedBy (M:=M) ((fun p : A×A => (q p.1,q p.2)) '' R) (f∘j) := by
  refine ⟨h.1.image _,hom_comp hj h.2.1,?_,?_⟩
  · intro c
    obtain ⟨a,rfl⟩ := h.2.2.1 c
    exact ⟨q a,hjq a⟩
  · intro x y
    constructor
    · intro he
      have hg := (h.2.2.2 (j x) (j y)).mp he
      have hh := gen_map (S:=(fun p : A×A => (q p.1,q p.2)) '' R) hg q hq (fun a b hab =>
        gen_rel ⟨(a,b),hab,rfl⟩)
      simpa [hqj] using hh
    · intro hg
      exact gen_sound hg (f∘j) (hom_comp hj h.2.1) (by
        intro a b hab
        obtain ⟨⟨c,d⟩,hcd,hh⟩ := hab
        obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hh
        simp only [Function.comp_apply,hjq]
        exact (h.2.2.2 c d).mpr (gen_rel hcd))

end Miller

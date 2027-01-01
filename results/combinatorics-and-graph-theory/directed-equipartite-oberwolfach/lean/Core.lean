import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Function.Iterate
open Function
namespace Oberwolfach

-- Factors are maps whose every supported path has least positive return
-- time exactly t. Since each map preserves its support, f^t = id there
-- and t>0 imply bijectivity and partition into directed t-cycles.
structure Design (V I : Type*) (t : ℕ) (E : V → V → Prop) (S : I → V → Prop) where
  next : I → V → V
  closed : ∀ i x, S i x → S i (next i x)
  valid : ∀ i x, S i x → E x (next i x)
  period : ∀ i x, S i x → (next i)^[t] x = x
  least : ∀ i x, S i x → ∀ k : ℕ, 0 < k → k < t → (next i)^[k] x ≠ x
  cover : ∀ x y, E x y → ∃! i, S i x ∧ next i x = y

def full {V I : Type*} : I → V → Prop := fun _ _=>True
def equip {L F : Type*} (x y : L × F) : Prop := x.1 ≠ y.1
def Complete (n m t:ℕ) : Prop :=
  Nonempty (Design (Fin n × Fin m) (Fin ((n-1)*m)) t equip full)

def missing {U W F : Type*} (x y : (U ⊕ W) × F) : Prop :=
  x.1 ≠ y.1 ∧ (∃ u, x.1=Sum.inl u) ∨ x.1 ≠ y.1 ∧ (∃ u, y.1=Sum.inl u)

def inclSupport {U W F I J : Type*} : (I ⊕ J) → ((U ⊕ W) × F) → Prop
  | .inl _, _ => True
  | .inr _, x => ∃ u, x.1=Sum.inl u

def Incomplete (a h t:ℕ) : Prop :=
  Nonempty (Design ((Fin a ⊕ Fin h) × ZMod t) (Fin (a*t) ⊕ Fin ((h-1)*t)) t missing inclSupport)

-- A frame on u groups of a part labels, each coordinate in ZMod t.
-- Factors are indexed by the omitted group and an index.
def frameEdge {G L F : Type*} (x y : (G × L) × F) : Prop := x.1.1 ≠ y.1.1
def frameSupport {G L F J : Type*} (i : G × J) (x : (G × L) × F) : Prop := x.1.1 ≠ i.1
def Frame (u a t:ℕ) : Prop :=
  Nonempty (Design ((Fin u × Fin a) × ZMod t) (Fin u × Fin (a*t)) t frameEdge frameSupport)

theorem iterate_mem {V I t E S} (D:Design V I t E S) (i:I) {x:V} (hx:S i x) (k:ℕ) :
    S i ((D.next i)^[k] x) := by
  induction k with
  | zero=> simpa using hx
  | succ k ih=>rw [Function.iterate_succ_apply']; exact D.closed i _ ih

theorem iterate_relabel {A B:Type*} (e:A≃B) (f:A→A) (k:ℕ) (x:B) :
    (fun z=>e (f (e.symm z)))^[k] x=e ((f^[k]) (e.symm x)) := by
  induction k with
  | zero=>simp
  | succ k ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]; simp

def relabel {V V' I I' : Type*} {t:ℕ} {E:V→V→Prop} {S:I→V→Prop}
    (D:Design V I t E S) (e:V≃V') (q:I≃I') :
    Design V' I' t (fun x y=>E (e.symm x) (e.symm y))
      (fun i x=>S (q.symm i) (e.symm x)) where
  next := fun i x=>e (D.next (q.symm i) (e.symm x))
  closed := by intro i x hx; simpa using D.closed (q.symm i) (e.symm x) hx
  valid := by intro i x hx; simpa using D.valid (q.symm i) (e.symm x) hx
  period := by intro i x hx; rw [iterate_relabel,D.period _ _ hx,e.apply_symm_apply]
  least := by
    intro i x hx k hk hkt H
    rw [iterate_relabel] at H
    exact D.least (q.symm i) _ hx k hk hkt (e.injective (H.trans (e.apply_symm_apply x).symm))
  cover := by
    intro x y he
    obtain ⟨i,hi,hu⟩:=D.cover (e.symm x) (e.symm y) he
    refine ⟨q i,⟨by simpa using hi.1,by simpa [hi.2]⟩,?_⟩
    intro j hj
    have H := hu (q.symm j) ⟨hj.1,e.injective (by simpa using hj.2)⟩
    simpa using congrArg q H

def convert {V I:Type*} {t:ℕ} {E E':V→V→Prop} {S S':I→V→Prop}
    (D:Design V I t E S) (he:∀ x y,E x y ↔ E' x y) (hs:∀ i x,S i x ↔ S' i x) :
    Design V I t E' S' where
  next := D.next
  closed := fun i x h=>(hs _ _).1 (D.closed _ _ ((hs _ _).2 h))
  valid := fun i x h=>(he _ _).1 (D.valid _ _ ((hs _ _).2 h))
  period := fun i x h=>D.period _ _ ((hs _ _).2 h)
  least := fun i x h=>D.least _ _ ((hs _ _).2 h)
  cover := by
    intro x y hy
    obtain ⟨i,hi,hu⟩:=D.cover x y ((he _ _).2 hy)
    exact ⟨i,⟨(hs _ _).1 hi.1,hi.2⟩,fun j hj=>hu j ⟨(hs _ _).2 hj.1,hj.2⟩⟩

end Oberwolfach

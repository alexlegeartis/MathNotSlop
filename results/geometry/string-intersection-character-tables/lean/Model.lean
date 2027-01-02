import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic
namespace StringIP
open Set
variable {G : Type*} [Group G] {n : ℕ}
def gen (r : Fin n → G) (I : Finset (Fin n)) : Subgroup G :=
  Subgroup.closure (r '' (I : Set (Fin n)))
def IP (r : Fin n → G) : Prop :=
  ∀ I J, gen r I ⊓ gen r J = gen r (I∩J)
def IPon (r : Fin n → G) (K : Finset (Fin n)) : Prop :=
  ∀ I J, I ⊆ K → J ⊆ K → gen r I ⊓ gen r J = gen r (I∩J)
def IsString (r : Fin n → G) : Prop :=
  ∀ i j : Fin n, i.val+1<j.val → Commute (r i) (r j)
def Inv (r : Fin n → G) : Prop :=
  ∀ i, r i*r i=1 ∧ r i≠1
def Generates (r : Fin n→G) : Prop := gen r Finset.univ = ⊤
lemma gen_mem {r : Fin n→G} {I : Finset (Fin n)} {i : Fin n} (hi : i∈I) :
    r i∈gen r I := Subgroup.subset_closure ⟨i,hi,rfl⟩
lemma gen_mono {r : Fin n→G} {I J : Finset (Fin n)} (h : I⊆J) : gen r I≤gen r J :=
  Subgroup.closure_mono (Set.image_mono h)
@[simp] lemma gen_empty (r:Fin n→G) : gen r ∅=⊥ := by simp [gen]
lemma gen_single (r : Fin n→G) (i : Fin n) : gen r {i}=Subgroup.zpowers (r i) := by
  simp [gen,←Subgroup.zpowers_eq_closure]
def SameMarks (r s : Fin n→G) : Prop :=
  (∀ i, IsConj (r i) (s i)) ∧
  (∀ i j : Fin n, i.val+1=j.val → orderOf (r i*r j)=orderOf (s i*s j))
end StringIP

import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace ZB
open Finset
noncomputable section

abbrev PMap (n : ℕ) := Fin n → Option (Fin n)
def compose {n : ℕ} (f g : PMap n) : PMap n := fun i => (f i).bind g
def Contract {n : ℕ} (f : PMap n) : Prop :=
  ∀ i j p q, f i = some p → f j = some q → Nat.dist p.val q.val ≤ Nat.dist i.val j.val
def Idem {n : ℕ} (f : PMap n) : Prop := compose f f = f
def fixSet {n : ℕ} (f : PMap n) : Finset (Fin n) := univ.filter (fun j => f j = some j)
def imageSet {n : ℕ} (f : PMap n) : Finset (Fin n) :=
  univ.filter (fun j => ∃ i, f i = some j)
def occupied {ι : Type*} {m : ℕ} (f : Fin m → Option ι) : ℕ :=
  (univ.filter (fun k => (f k).isSome)).card
abbrev GoodMap (n : ℕ) := {f : PMap n // Contract f ∧ Idem f}
abbrev MapAt (n : ℕ) (S : Finset (Fin n)) :=
  {f : PMap n // Contract f ∧ Idem f ∧ fixSet f = S}
noncomputable instance (n : ℕ) : Fintype (GoodMap n) := Fintype.ofFinite _
noncomputable instance (n : ℕ) (S : Finset (Fin n)) : Fintype (MapAt n S) := Fintype.ofFinite _

def TailGood {ι : Type*} (z : ι → ℕ) (i : ι) {m : ℕ} (f : Fin m → Option ι) : Prop :=
  (∀ k j, f k = some j → Nat.dist (z i) (z j) ≤ k.val+1) ∧
  (∀ k l j j', f k = some j → f l = some j' → Nat.dist (z j) (z j') ≤ Nat.dist k.val l.val)
abbrev Tail {ι : Type*} (z : ι → ℕ) (i : ι) (m : ℕ) :=
  {f : Fin m → Option ι // TailGood z i f}
noncomputable instance {ι : Type*} [Fintype ι] (z : ι→ℕ) (i : ι) (m : ℕ) : Fintype (Tail z i m) := Fintype.ofFinite _
def tailPoly {ι R : Type*} [Fintype ι] [CommSemiring R] (z : ι→ℕ) (i : ι) (m : ℕ) (v:R) : R :=
  ∑ t : Tail z i m, v ^ occupied t.val

lemma idem_iff {n : ℕ} (f : PMap n) : Idem f ↔ ∀ i j, f i = some j → f j = some j := by
  constructor
  · intro h i j hj
    have he := congrFun h i
    simpa [compose,hj] using he
  · intro h
    funext i
    cases hi : f i with
    | none => simp [compose,hi]
    | some j => simpa [compose,hi] using h i j hi

@[simp] lemma mem_fixSet {n : ℕ} (f : PMap n) (i : Fin n) : i∈fixSet f ↔ f i=some i := by simp [fixSet]
@[simp] lemma mem_imageSet {n : ℕ} (f : PMap n) (i : Fin n) : i∈imageSet f ↔ ∃ j,f j=some i := by simp [imageSet]
lemma image_fixed {n : ℕ} (f : PMap n) (hf : Idem f) : imageSet f=fixSet f := by
  ext j
  simp only [mem_imageSet,mem_fixSet]
  exact ⟨fun ⟨i,hi⟩ => (idem_iff f).mp hf i j hi,fun h => ⟨j,h⟩⟩

lemma empty_of_fix_empty {n : ℕ} {f : PMap n} (hf : Idem f) (h : fixSet f=∅) : f = fun _ => none := by
  funext i
  cases hi : f i with
  | none => rfl
  | some j =>
    have he := (idem_iff f).mp hf i j hi
    have hj : j∈fixSet f := (mem_fixSet f j).mpr he
    rw [h] at hj
    exact (notMem_empty j hj).elim

lemma center_fixed {n : ℕ} {f : PMap n} (hf : Contract f) {a b x y : Fin n}
    (ha : f a=some a) (hb : f b=some b) (hx : f x=some y)
    (hax : a.val≤x.val) (hxb : x.val≤b.val) : x=y := by
  have h1 := hf a x a y ha hx
  have h2 := hf b x b y hb hx
  apply Fin.ext
  unfold Nat.dist at h1 h2
  omega

lemma dist_reflect {x y b : ℕ} (hx : x≤b) (hy : y≤b) : Nat.dist (b-x) (b-y)=Nat.dist x y := by
  unfold Nat.dist; omega
lemma dist_translate {x y a : ℕ} (hx : a≤x) (hy : a≤y) : Nat.dist (x-a) (y-a)=Nat.dist x y := by
  unfold Nat.dist; omega

end
end ZB

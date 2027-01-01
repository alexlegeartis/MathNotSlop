import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
namespace FA

inductive Letter where
  | a | b | c
  deriving DecidableEq, Repr
open Letter
abbrev Word := List Letter
abbrev NonemptyWord := {x : Word // x ≠ []}
abbrev Pair := NonemptyWord × NonemptyWord
def x (p : Pair) : Word := p.1.val
def y (p : Pair) : Word := p.2.val

def componentWord {A : Type*} (u v w x y : List A) : List A :=
  x ++ u ++ v ++ x ++ v ++ w ++ u ++ y ++ u ++ v ++ w ++ y

def component (u v w : Word) (p : Pair) : Word :=
  componentWord u v w (x p) (y p)

def u0 : Word := List.replicate 4 a ++ [b] ++ List.replicate 8 a ++ [b] ++ List.replicate 4 a
def v0 : Word := [b] ++ List.replicate 7 a ++ [b,c,a,c,a,a,b,c,a,b]
def w0 : Word := [c,a,a,b,c,b,c,a,b,c,a,b,c,b,c,a,b,c]
def D0 : Word := u0 ++ v0 ++ w0
def alpha (p : Pair) : Word := component u0 v0 w0 p
def beta (p : Pair) : Word := component [a] [b] [c] p

abbrev Fibre {A B : Type*} (f : A → B) (t : B) := {z : A // f z=t}
def AtMost (n : ℕ) (A : Type*) : Prop := Nonempty (A ↪ Fin n)
def ExactlyDegree {A B : Type*} (f : A→B) (n : ℕ) : Prop :=
  (∀ t, AtMost n (Fibre f t)) ∧ ∃ t, Nonempty (Fin n ↪ Fibre f t)

/-- No nonempty proper prefix of s is a nonempty proper suffix of t.
Equality of lengths is necessary, so the common cut length i is enough. -/
def NoCommon (s t : Word) : Prop :=
  ∀ i : Fin s.length, 0<i.val → i.val<t.length → s.take i.val ≠ t.drop (t.length-i.val)

/-- The literal condition (iv), for all nonempty proper prefixes and suffixes
of s, and all intervening words t. Two cut lengths are allowed. -/
def NoIntertwine (s : Word) : Prop :=
  ∀ (i j : Fin s.length), 0<i.val → 0<j.val → ∀ t : Word,
    s.take i.val ++ t ≠ t ++ s.drop (s.length-j.val)

abbrev EndsEqual (s : Word) : Prop := s.head?=s.getLast?

/-- All four conditions plus nonemptiness in Mateescu–Salomaa (1994), Lemma 9 p240.
The nonempty proper prefixes/suffixes use their length as a finite index. -/
structure MSHyp (u v w : Word) : Prop where
  un : u≠[]
  vn : v≠[]
  wn : w≠[]
  uv : u.length=v.length
  uw : u.length=w.length
  eu : EndsEqual u
  ev : EndsEqual v
  ew : EndsEqual w
  border : NoCommon (u++v++w) (u++v++w)
  vw : NoCommon v w
  iv : NoIntertwine (u++v)

def DifferentACount (s : Word) : Prop :=
  ∀ i : Fin s.length,0<i.val → (s.take i.val).count a ≠ (s.drop (s.length-i.val)).count a

/-- Distinct a-counts on matching proper cuts suffice for the published condition (iv).
Any equation p t = t q has equal p/q lengths and letter counts. -/
theorem noIntertwine_of_count {s : Word} (h : DifferentACount s) : NoIntertwine s := by
  intro i j hi hj t he
  have E := congrArg List.length he
  simp only [List.length_append,List.length_take,List.length_drop] at E
  have hij : i.val=j.val := by
    rw [Nat.min_eq_left i.isLt.le] at E
    omega
  have C := congrArg (List.count a) he
  simp only [List.count_append] at C
  have C' : (s.take i.val).count a=(s.drop (s.length-j.val)).count a := by omega
  rw [←hij] at C'
  exact h i hi C'

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem alpha_hyp : MSHyp u0 v0 w0 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,?_⟩
  · unfold NoCommon
    decide
  · unfold NoCommon
    decide
  · apply noIntertwine_of_count
    unfold DifferentACount
    decide

theorem beta_hyp : MSHyp [a] [b] [c] := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,?_⟩
  · unfold NoCommon; decide
  · unfold NoCommon; decide
  · apply noIntertwine_of_count
    unfold DifferentACount; decide

def wordPow {A : Type*} (s : List A) (i : ℕ) : List A := (List.replicate i s).flatten
def ProperOrEmpty (s t : Word) : Prop := s=[] ∨ ∃ i : Fin t.length, 0<i.val ∧ s=t.take i.val

/-- Exact general solution form in Claim A1 (pp240–242), with shorter first entry first. -/
def A1Form (u v w : Word) (p q : Pair) : Prop :=
  ∃ (nu mu zeta eta : Word) (i j : ℕ),
    ProperOrEmpty zeta (nu++u++v++w) ∧ ProperOrEmpty eta (nu++v++w++u) ∧
    zeta++v++w++u++mu=nu++u++v++w++zeta ∧
    eta++u++v++w++mu=nu++v++w++u++eta ∧
    x p=w++wordPow (nu++u++v++w) i++zeta ∧
    y p=mu++u++v++w++wordPow (nu++v++w++u) j++eta ∧
    x q=w++wordPow (nu++u++v++w) i++zeta++u++v++w++nu ∧
    y q=wordPow (nu++v++w++u) j++eta

/-- Abstract statements of the two published component results. Both are proved
internally in ComponentBound.lean and Periodic.lean, with the original conditions.
The unconditional family uses those proofs, not external premises or axioms. -/
def MSBound : Prop := ∀ u v w : Word, MSHyp u v w → ∀ t : Word,
    Nonempty (Fibre (component u v w) t ↪ Bool)
def MSShape : Prop := ∀ u v w : Word, MSHyp u v w → ∀ p q : Pair,
    component u v w p=component u v w q → (x p).length<(x q).length → A1Form u v w p q
end FA

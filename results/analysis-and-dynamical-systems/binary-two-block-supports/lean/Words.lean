import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

open Set Function
open scoped BigOperators
namespace BinaryTwoBlock

abbrev Word := List Bool

def run (a : ℕ) : Word := List.replicate a true
def mixed (a : ℕ) : Word := run a ++ [false] ++ run a
def alt : ℕ → Word
| 0=>[true]
| a+1=>true::false::alt a

def swap (w : Word) : Word := w.map (!·)

def Contains (w v : Word) : Prop := ∃ u z : Word,w=u++v++z

def ShortestMissing (P : Word→Prop) (w : Word) : Prop :=
  ¬P w ∧ ∀ v : Word,v.length<w.length→P v

def MinimalMissing (P : Word→Prop) (w : Word) : Prop :=
  ¬P w ∧ ∀ v : Word,Contains w v→v.length<w.length→P v

def Pattern (w : Word) : Prop :=
  ∃ a : ℕ,0<a ∧ (w=run a ∨ w=mixed a ∨ w=alt a ∨
    w=swap (run a) ∨ w=swap (mixed a) ∨ w=swap (alt a))

theorem run_length (a : ℕ) : (run a).length=a := List.length_replicate

theorem mixed_length (a : ℕ) : (mixed a).length=2*a+1 := by simp [mixed,run]; omega

theorem alt_length (a : ℕ) : (alt a).length=2*a+1 := by
  induction a with
  | zero=>rfl
  | succ a ih=>simp [alt,ih]; omega

@[simp] theorem swap_length (w : Word) : (swap w).length=w.length := by simp [swap]
@[simp] theorem swap_append (u v : Word) : swap (u++v)=swap u++swap v := List.map_append
@[simp] theorem swap_cons (b : Bool) (w : Word) : swap (b::w)=(!b)::swap w := rfl
@[simp] theorem swap_nil : swap []=[] := rfl
@[simp] theorem swap_swap (w : Word) : swap (swap w)=w := by
  induction w with
  | nil=>rfl
  | cons b w ih=>cases b <;> simp [ih]

theorem contains_refl (w : Word) : Contains w w := ⟨[],[],by simp⟩
theorem contains_trans {w u v : Word} (h1 : Contains w u) (h2 : Contains u v) : Contains w v := by
  obtain ⟨a,b,rfl⟩ := h1
  obtain ⟨c,d,rfl⟩ := h2
  exact ⟨a++c,d++b,by simp [List.append_assoc]⟩
theorem contains_length {w v : Word} (h : Contains w v) : v.length≤w.length := by
  obtain ⟨u,z,rfl⟩ := h
  simp; omega
theorem contains_eq_of_length {w v : Word} (h : Contains w v) (he : v.length=w.length) : v=w := by
  obtain ⟨u,z,rfl⟩ := h
  have hu : u.length=0 := by simp at he; omega
  have hz : z.length=0 := by simp at he; omega
  simp [List.length_eq_zero_iff.mp hu,List.length_eq_zero_iff.mp hz]
theorem contains_swap_iff (w v : Word) : Contains (swap w) (swap v) ↔ Contains w v := by
  constructor
  · rintro ⟨u,z,h⟩
    exact ⟨swap u,swap z,by simpa using congrArg swap h⟩
  · rintro ⟨u,z,rfl⟩
    exact ⟨swap u,swap z,by simp⟩

theorem alt_append (a : ℕ) : alt (a+1)=alt a++[false,true] := by
  induction a with
  | zero=>rfl
  | succ a ih=>
    change true::false::alt (a+1)=(true::false::alt a)++[false,true]
    rw [ih]
    rfl
theorem alt_sandwich (a : ℕ) : alt (a+1)=[true]++swap (alt a)++[true] := by
  induction a with
  | zero=>rfl
  | succ a ih=>
    calc
      alt (a+1+1)=alt (a+1)++[false,true] := alt_append _
      _=([true]++swap (alt a)++[true])++[false,true] := congrArg (fun w=>w++[false,true]) ih
      _=[true]++swap (alt (a+1))++[true] := by rw [alt_append a,swap_append]; simp [swap,List.append_assoc]

theorem alt_contains {a b : ℕ} (h : a≤b) : Contains (alt b) (alt a) := by
  induction b with
  | zero=>
    have he : a=0 := by omega
    rw [he]
    exact contains_refl _
  | succ b ih=>
    by_cases he : a=b+1
    · subst a; exact contains_refl _
    · have h' : a≤b := by omega
      exact contains_trans ⟨[],[false,true],by simp [alt_append]⟩ (ih h')

theorem run_count_true (a : ℕ) : (run a).count true=a := by simp [run]
theorem mixed_count_true (a : ℕ) : (mixed a).count true=2*a := by simp [mixed,run]; omega
theorem alt_count_true (a : ℕ) : (alt a).count true=a+1 := by
  induction a with
  | zero=>rfl
  | succ a ih=>simp [alt,ih]

-- Cylinder axioms of every stationary 1-dependent binary process.
-- In particular, the gap identity is exactly summing the ignored middle bit.
structure Law where
  p : Word→ℝ
  nonneg : ∀ w,0≤p w
  empty : p []=1
  left : ∀ w,p (false::w)+p (true::w)=p w
  right : ∀ w,p (w++[false])+p (w++[true])=p w
  gap : ∀ u v,p (u++[false]++v)+p (u++[true]++v)=p u*p v

def occurs (P : Law) (w : Word) := 0<P.p w

theorem p_cons_le (P : Law) (b : Bool) (w : Word) : P.p (b::w)≤P.p w := by
  have h := P.left w
  cases b <;> linarith [P.nonneg (false::w),P.nonneg (true::w)]

theorem p_snoc_le (P : Law) (b : Bool) (w : Word) : P.p (w++[b])≤P.p w := by
  have h := P.right w
  cases b <;> linarith [P.nonneg (w++[false]),P.nonneg (w++[true])]

theorem p_prefix_le (P : Law) (u v : Word) : P.p (u++v)≤P.p v := by
  induction u with
  | nil=>simp
  | cons b u ih=>exact (p_cons_le P b (u++v)).trans ih

theorem p_suffix_le (P : Law) (u v : Word) : P.p (u++v)≤P.p u := by
  induction v using List.reverseRecOn with
  | nil=>simp
  | append_singleton v b ih=>
    rw [←List.append_assoc]; exact (p_snoc_le P b (u++v)).trans ih

theorem p_contained_le (P : Law) {w v : Word} (h : Contains w v) : P.p w≤P.p v := by
  obtain ⟨u,z,rfl⟩ := h
  rw [List.append_assoc]
  exact (p_prefix_le P u (v++z)).trans (p_suffix_le P v z)

theorem p_zero_extension (P : Law) {w : Word} (h : P.p w=0) (u v : Word) :
    P.p (u++w++v)=0 := le_antisymm (h ▸ p_contained_le P ⟨u,v,rfl⟩) (P.nonneg _)

theorem shortest_zero (P : Law) {w : Word} (h : ShortestMissing (occurs P) w) : P.p w=0 :=
  le_antisymm (le_of_not_gt h.1) (P.nonneg _)

theorem shortest_nonempty (P : Law) {w : Word} (h : ShortestMissing (occurs P) w) : w≠[] := by
  rintro rfl; exact h.1 (by unfold occurs; rw [P.empty]; norm_num)

noncomputable def swapLaw (P : Law) : Law where
  p := P.p ∘ swap
  nonneg := fun w=>P.nonneg _
  empty := P.empty
  left := fun w=>by simpa [swap,Function.comp_def,add_comm] using P.left (swap w)
  right := fun w=>by simpa [Function.comp_def,swap_append,swap,add_comm] using P.right (swap w)
  gap := fun u v=>by simpa [Function.comp_def,swap_append,swap,add_comm] using P.gap (swap u) (swap v)

theorem shortest_swap (P : Law) {w : Word} (h : ShortestMissing (occurs P) (swap w)) :
    ShortestMissing (occurs (swapLaw P)) w := by
  refine ⟨h.1,fun v hv=>?_⟩
  exact h.2 (swap v) (by simpa using hv)

end BinaryTwoBlock

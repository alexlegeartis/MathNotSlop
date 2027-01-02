import Base
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Factorial.Basic
open Set TopologicalSpace Topology Function
namespace FGP
abbrev A (K : Type*) := K ⊕ Unit
abbrev Word (K : Type*) := List (A K)
def mark {K : Type*} : A K := Sum.inr ()
def allowed {K : Type*} (f : K→K) (a b : A K) : Prop := match a,b with
  | .inl x,.inl y => f x=y
  | _,_ => True
lemma allowed_left {K : Type*} (f : K→K) (a : A K) : allowed f mark a := by cases a <;> trivial
lemma allowed_right {K : Type*} (f : K→K) (a : A K) : allowed f a mark := by cases a <;> trivial
def segment {K : Type*} (f : K→K) (x : K) (n : ℕ) : Word K :=
  List.ofFn fun i : Fin n => Sum.inl ((f^[i.val]) x)
@[simp] lemma segment_len {K : Type*} (f : K→K) (x : K) (n : ℕ) : (segment f x n).length=n := List.length_ofFn
lemma segment_get {K : Type*} (f : K→K) (x : K) {n j : ℕ} (hj : j<n) :
    (segment f x n)[j]? = some (Sum.inl ((f^[j]) x)) := by
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simp [segment]
lemma segment_chain {K : Type*} (f : K→K) (x : K) (n : ℕ) : (segment f x n).IsChain (allowed f) := by
  rw [segment,List.isChain_ofFn]
  intro j hj
  change f ((f^[j]) x) = (f^[j+1]) x
  exact (Function.iterate_succ_apply' f j x).symm
/-- A literal occurrence in a finite word, indexed from zero. -/
def Copy {α : Type*} (w v : List α) (j : ℕ) : Prop :=
  j+w.length≤v.length ∧ ∀ k, k<w.length → v[j+k]?=w[k]?
lemma copy_refl {α : Type*} (w : List α) : Copy w w 0 := by simp [Copy]
lemma copy_trans {α : Type*} {w v u : List α} {i j : ℕ} (h : Copy w v i) (g : Copy v u j) :
    Copy w u (j+i) := by
  refine ⟨by have h1:=h.1; have h2:=g.1; omega,?_⟩
  intro k hk
  rw [Nat.add_assoc,g.2 (i+k) (by have h1:=h.1; omega),h.2 k hk]
lemma copy_app_l {α : Type*} (w v : List α) : Copy w (w++v) 0 := by
  refine ⟨by simp,?_⟩
  intro k hk; simpa using List.getElem?_append_left (l₂:=v) hk
lemma copy_app_r {α : Type*} (w v : List α) : Copy v (w++v) w.length := by
  refine ⟨by simp,?_⟩
  intro k hk
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
lemma copy_get {α : Type*} {w v : List α} {j k : ℕ} (h : Copy w v j) (hk : k<w.length) :
    v[j+k]'(by have H:=h.1; omega)=w[k] := by
  have H:=h.2 k hk
  rw [List.getElem?_eq_getElem (by have H:=h.1; omega : j+k<v.length),List.getElem?_eq_getElem hk] at H
  exact Option.some.inj H
structure Block {K : Type*} (f : K→K) where
  w : Word K
  first : w.head?=some mark
  last : w.getLast?=some mark
  chain : w.IsChain (allowed f)
variable {K : Type*} {f : K→K}
lemma Block.pos (W : Block f) : 0<W.w.length := by
  by_contra hn
  have H : W.w=[] := List.length_eq_zero_iff.mp (by omega)
  have he := W.first; simp [H] at he
lemma Block.ne (W : Block f) : W.w ≠ [] := fun h=>by have H:=W.pos; simp [h] at H
def firstBlock (f : K→K) : Block f := ⟨[mark],rfl,rfl,List.IsChain.singleton _⟩
structure Builder (W : Block f) where
  b : Block f
  origins : ∀ j, b.w[j]?=some mark → ∃ p, Copy W.w b.w p ∧ p≤j ∧ j<p+W.w.length
lemma marker_lt {w : Word K} {j : ℕ} (h : w[j]?=some mark) : j<w.length := by
  by_contra hn
  rw [List.getElem?_eq_none_iff.mpr (by omega)] at h; contradiction
def Builder.init (W : Block f) : Builder W :=
  ⟨W,fun j h=>⟨0,copy_refl _,Nat.zero_le _,by simpa using marker_lt h⟩⟩
def appendBlock (U W : Block f) (x : K) (n : ℕ) : Block f where
  w := (U.w++segment f x n)++W.w
  first := by
    rw [List.head?_append_of_ne_nil _ (by simp [U.ne]),List.head?_append_of_ne_nil _ U.ne,U.first]
  last := by rw [List.getLast?_append_of_ne_nil _ W.ne,W.last]
  chain := (U.chain.append (segment_chain f x n) (by
    intro a ha b hb; rw [U.last] at ha; have he : mark=a := by simpa using ha
    rw [← he]; exact allowed_left f b)).append W.chain (by
    intro a ha b hb; rw [W.first] at hb; have he : mark=b := by simpa using hb
    rw [← he]; exact allowed_right f a)
@[simp] lemma append_length (U W : Block f) (x : K) (n : ℕ) :
    (appendBlock U W x n).w.length=U.w.length+n+W.w.length := by simp [appendBlock,Nat.add_assoc]
lemma append_old (U W : Block f) (x : K) (n : ℕ) : Copy U.w (appendBlock U W x n).w 0 := by
  simpa [appendBlock] using copy_trans (copy_app_l U.w (segment f x n)) (copy_app_l (U.w++segment f x n) W.w)
lemma append_new (U W : Block f) (x : K) (n : ℕ) : Copy W.w (appendBlock U W x n).w (U.w.length+n) := by
  simpa [appendBlock,segment_len] using copy_app_r (U.w++segment f x n) W.w
lemma append_gap (U W : Block f) (x : K) (n : ℕ) : Copy (segment f x n) (appendBlock U W x n).w U.w.length := by
  simpa [appendBlock] using copy_trans (copy_app_r U.w (segment f x n)) (copy_app_l (U.w++segment f x n) W.w)
def Builder.extend {W : Block f} (U : Builder W) (x : K) (n : ℕ) : Builder W where
  b := appendBlock U.b W x n
  origins := by
    intro j hj
    have hl := marker_lt hj
    rw [append_length] at hl
    by_cases h0 : j<U.b.w.length
    · have hJ := (append_old U.b W x n).2 j h0
      simp only [Nat.zero_add] at hJ
      obtain ⟨p,hp,hpj,hjl⟩ := U.origins j (hJ.symm.trans hj)
      exact ⟨p,by simpa using copy_trans hp (append_old U.b W x n),hpj,hjl⟩
    by_cases h1 : j<U.b.w.length+n
    · let k := j-U.b.w.length
      have hk : k<n := by dsimp [k]; omega
      have hsum : U.b.w.length+k=j := by dsimp [k]; omega
      have H := (append_gap U.b W x n).2 k (by simpa using hk)
      rw [hsum,segment_get f x hk,hj] at H
      simp [mark] at H
    · exact ⟨U.b.w.length+n,append_new _ _ _ _,by omega,hl⟩
lemma Builder.old {W : Block f} (U : Builder W) (x : K) (n : ℕ) : Copy U.b.w (U.extend x n).b.w 0 := append_old _ _ _ _
lemma Builder.new {W : Block f} (U : Builder W) (x : K) (n : ℕ) : Copy W.w (U.extend x n).b.w (U.b.w.length+n) := append_new _ _ _ _
lemma Builder.gap {W : Block f} (U : Builder W) (x : K) (n : ℕ) : Copy (segment f x n) (U.extend x n).b.w U.b.w.length := append_gap _ _ _ _
@[simp] lemma Builder.extend_len {W : Block f} (U : Builder W) (x : K) (n : ℕ) :
    (U.extend x n).b.w.length = U.b.w.length+n+W.w.length := append_length _ _ _ _
end FGP

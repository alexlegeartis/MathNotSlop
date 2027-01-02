import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
namespace Fano
open Finset
abbrev Pt := Fin 7
abbrev Triple := Finset Pt
def line : Triple := {0,1,2}
def lines : Finset Triple := {line,{0,3,4},{0,5,6},{1,3,5},{1,4,6},{2,3,6},{2,4,5}}
def bases : Finset Triple := (univ.powersetCard 3).filter fun S => S ∉ lines
def g : Pt → Pt := ![0,2,1,5,6,4,3]
def h : Pt → Pt := ![1,3,5,2,0,6,4]
def root : Triple := {0,1,3}
def go (f : Pt → Pt) (S : Triple) := S.image f
def orbit : ℕ → Finset Triple
  | 0 => {root}
  | k+1 => orbit k ∪ (orbit k).image (go g) ∪ (orbit k).image (go h)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
lemma g_ok : (∀ i j, g i = g j → i=j) ∧ bases.image (go g)=bases := by decide +kernel
lemma h_ok : (∀ i j, h i = h j → i=j) ∧ bases.image (go h)=bases := by decide +kernel
lemma covers : orbit 5 = bases := by decide +kernel
def Invariant {α : Type*} (w : Triple → α) :=
  ∀ f : Pt → Pt, Function.Injective f → bases.image (go f)=bases → ∀ S ∈ bases, w (go f S)=w S
lemma same {α : Type*} (w : Triple → α) (hw : Invariant w) : ∀ S ∈ bases, w S=w root := by
  have hr : ∀ k, ∀ S ∈ orbit k, S∈bases ∧ w S=w root := by
    intro k
    induction k with
    | zero =>
      intro S hs
      have e : S=root := mem_singleton.mp hs
      subst S
      exact ⟨by decide +kernel,rfl⟩
    | succ k ih =>
      have step (f : Pt → Pt) (hf : (∀ i j, f i=f j → i=j) ∧ bases.image (go f)=bases)
          (S : Triple) (hm : S∈(orbit k).image (go f)) : S∈bases ∧ w S=w root := by
        obtain ⟨T,ht,rfl⟩ := mem_image.mp hm
        obtain ⟨hb,he⟩ := ih T ht
        exact ⟨hf.2 ▸ (mem_image_of_mem (go f) hb : go f T ∈ bases.image (go f)),
          (hw f (fun {_ _} => hf.1 _ _) hf.2 T hb).trans he⟩
      intro S hs
      rw [orbit,mem_union,mem_union] at hs
      rcases hs with (a|a)|a
      · exact ih _ a
      · exact step g g_ok _ a
      · exact step h h_ok _ a
  intro S hs
  exact (hr 5 S (covers.symm ▸ hs)).2
def hits (S : Triple) := (S ∩ line).card
def layer (i : ℕ) := bases.filter fun S => hits S=i
lemma counts : (layer 0).card=4 ∧ (layer 1).card=12 ∧ (layer 2).card=12 ∧ (layer 3).card=0 :=
  by decide +kernel
lemma rows : ∀ S∈bases, S.card=3 ∧ hits S ≤ 2 := by decide +kernel
end Fano

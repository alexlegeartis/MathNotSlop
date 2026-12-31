import Mathlib.Data.Set.Basic
namespace FiberAux
variable {ι : Type} {X : ι → Type} {E : ((i : ι) → X i) → ((i : ι) → X i) → Prop}
def fiber (x : (i : ι) → X i) (i : ι) := {z : (j : ι) → X j | ∀ j, j ≠ i → z j = x j}
def clique (E : ((i : ι) → X i) → ((i : ι) → X i) → Prop)
    (C : Set ((i : ι) → X i)) := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → E x y

theorem contained (one : ∀ x y, E x y → ∃ i, y ∈ fiber x i)
    {C : Set ((i : ι) → X i)} (hc : clique E C)
    {x y : (i : ι) → X i} (hx : x ∈ C) (hy : y ∈ C) {i : ι}
    (hd : x i ≠ y i) : C ⊆ fiber x i := by
  have only : ∀ a b, E a b → a i ≠ b i → b ∈ fiber a i := by
    intro a b h ne
    obtain ⟨k,hk⟩ := one a b h
    have e : i = k := by
      by_contra neq
      exact ne (hk i neq).symm
    exact e.symm ▸ hk
  have pair : ∀ a ∈ C, ∀ b ∈ C, a i ≠ b i → b ∈ fiber a i :=
    fun a ha b hb hn => only a b (hc a ha b hb (fun e => hn (congrFun e i))) hn
  intro z hz j hj
  by_cases h : x i = z i
  · exact (pair y hy z hz (fun e => hd (h.trans e.symm)) j hj).trans
      (pair x hx y hy hd j hj)
  · exact pair x hx z hz h j hj

theorem maximal (one : ∀ x y, E x y → ∃ i, y ∈ fiber x i)
    {x y : (i : ι) → X i} {i : ι} (hy : y ∈ fiber x i) (hd : x i ≠ y i)
    {C : Set ((i : ι) → X i)} (hc : clique E C) (sub : fiber x i ⊆ C) :
    C = fiber x i :=
  Set.Subset.antisymm (contained one hc (sub (show x ∈ fiber x i from fun _ _ => rfl))
    (sub hy) hd) sub
end FiberAux

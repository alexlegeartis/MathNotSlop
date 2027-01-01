import Actual
open Finset
namespace Trace
variable {n d s a b k c : ℕ}
def flipChoice (h : s=a+b) : Choice n d s a b → Choice n d s a b
  | .inl (U,u) => .inr (U,(boundaryEquiv h).symm u)
  | .inr (U,v) => .inl (U,boundaryEquiv h v)
lemma flip_involutive (h : s=a+b) : Function.Involutive (flipChoice (n:=n) (d:=d) h) := by
  intro w
  cases w with
  | inl v => rcases v with ⟨U,u⟩; simp [flipChoice]
  | inr v => rcases v with ⟨U,u⟩; simp [flipChoice]
lemma decode_flip (h : s=a+b) (w : Choice n d s a b) :
    decode (flipChoice h w)=(decode w)ᶜ := by
  cases w with
  | inl v =>
    rcases v with ⟨U,u⟩
    ext x; cases x <;> simp [flipChoice,decode,boundaryEquiv]
  | inr v =>
    rcases v with ⟨U,v⟩
    ext x; cases x <;> simp [flipChoice,decode,boundaryEquiv]
def PairPick (h : s=a+b) (F : Family n d s a b) : Prop :=
  ∀ w : Choice n d s a b, w∈collect F ↔ flipChoice h w∉collect F
lemma pairPick_iff (h : s=a+b) (F : Family n d s a b) :
    PairPick h F ↔ ∀ U, F.1 U=(bad a (F.2 U))ᶜ := by
  constructor
  · intro E U
    ext u
    have H := E (Sum.inl (U,u))
    rw [collect_inl] at H
    change u∈F.1 U ↔ Sum.inr (U,(boundaryEquiv h).symm u)∉collect F at H
    rw [collect_inr] at H
    rw [H,boundary_bad h,mem_compl]
    simp
  · intro E w
    cases w with
    | inl w =>
      rcases w with ⟨U,u⟩
      simp only [flipChoice,collect_inl,collect_inr]
      rw [E U,boundary_bad h,mem_compl]
      simp
    | inr w =>
      rcases w with ⟨U,v⟩
      simp only [flipChoice,collect_inl,collect_inr]
      rw [E U,boundary_bad h,mem_compl]
      simp
def ActualPairPick (S : Finset (Available n s k c d)) : Prop :=
  (∀ w : Available n s k c d, ∃ v : Available n s k c d, v.val=w.valᶜ) ∧
  ∀ w v : Available n s k c d, v.val=w.valᶜ → (w∈S ↔ v∉S)
lemma literal_pairPick (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n)
    (hs : s=a+b) (F : Family n d s a b) :
    ActualPairPick (lift hc hca hdb hdc F) ↔ PairPick hs F := by
  let e := choiceEquiv (s:=s) hc hca hdb hdc
  have E (w : Choice n d s a b) : (e w).val=decode w := rfl
  constructor
  · intro h w
    have H := h.2 (e w) (e (flipChoice hs w)) (by simp only [E,decode_flip])
    simpa [e,mem_lift_iff] using H
  · intro h
    refine ⟨fun w => ⟨e (flipChoice hs (e.symm w)),?_⟩,fun w v hv => ?_⟩
    · rw [E,decode_flip,← E,e.apply_symm_apply]
    · have hEq : v=e (flipChoice hs (e.symm w)) := by
        apply Subtype.ext
        rw [E,decode_flip,← E,e.apply_symm_apply,hv]
      rw [hEq]
      -- avoid rewriting w inside e.symm; simp using exact memberships
      have HW := h (e.symm w)
      have H1 := mem_lift_iff hc hca hdb hdc F (e.symm w)
      have H2 := mem_lift_iff hc hca hdb hdc F (flipChoice hs (e.symm w))
      simpa only [e.apply_symm_apply,Equiv.symm_apply_apply,e] using H1.trans (HW.trans (not_congr H2).symm)
end Trace

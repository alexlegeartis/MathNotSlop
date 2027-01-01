import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring
namespace Stroethoff
open Set
variable {X K : Type*} [Field K] {H : X → K} {s : Set X}
lemma exclusive (hi : (H '' s).Infinite) {a b c d k : K}
    (h : ∀ x ∈ s, a*(H x+c)+b*((H x)^2+d)=k) : a=0 ∧ b=0 := by
  have hh : ∀ t ∈ H '' s, a*(t+c)+b*(t^2+d)=k := by
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  obtain ⟨u,hu⟩ := hi.nonempty
  obtain ⟨v,hv,hvu⟩ := hi.exists_notMem_finite (finite_singleton u)
  obtain ⟨w,hw,hwn⟩ := hi.exists_notMem_finite ((finite_singleton v).insert u)
  have E (x : K) (hx : x ∈ H '' s) (hne : x ≠ u) : a+b*(x+u)=0 := by
    refine (mul_eq_zero.mp (show (x-u)*(a+b*(x+u))=0 from ?_)).resolve_left (sub_ne_zero.mpr hne)
    calc
      _ = (a*(x+c)+b*(x^2+d))-(a*(u+c)+b*(u^2+d)) := by ring
      _ = 0 := by rw [hh x hx,hh u hu,sub_self]
  have ev := E v hv hvu
  have ew := E w hw (fun e => hwn (Or.inl e))
  have e : b*(w-v)=0 := by
    calc
      _ = (a+b*(w+u))-(a+b*(v+u)) := by ring
      _ = 0 := by rw [ew,ev,sub_self]
  have hb := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (show w ≠ v from fun h => hwn (Or.inr h)))
  exact ⟨by simpa [hb] using ev,hb⟩
end Stroethoff

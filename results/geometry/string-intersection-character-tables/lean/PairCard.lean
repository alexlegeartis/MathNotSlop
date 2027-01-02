import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card
import Mathlib.Tactic
open Set Subgroup
namespace StringIP
theorem pair_card {G : Type*} [Group G] [Finite G] {u v : G}
    (hu : u*u=1) (hv : v*v=1) (hu1 : u≠1) (hv1 : v≠1) (_hne : u≠v) :
    Nat.card (Subgroup.closure ({u,v}:Set G)) = 2*orderOf (u*v) := by
  classical
  letI := Fintype.ofFinite G
  let d := u*v
  let H := Subgroup.zpowers d
  let K := Subgroup.closure ({u,v} : Set G)
  have hui : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu
  have hvi : v⁻¹ = v := inv_eq_of_mul_eq_one_right hv
  have dinv : d⁻¹=v*u := by simp [d,hui,hvi]
  have hd : d ∈ H := Subgroup.mem_zpowers d
  have no : u ∉ H := by
    intro h
    obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff u d).mp (mem_powers_iff_mem_zpowers.mpr
      (show u ∈ Subgroup.zpowers d from h))
    have comm : u*d=d*u := by rw [← hn]; exact (Commute.refl d).pow_left n
    have vu : v*u=d := by calc
      v*u = (u*d)*u := by simp [d,← mul_assoc,hu]
      _ = (d*u)*u := by rw [comm]
      _ = d := by rw [mul_assoc,hu,mul_one]
    have sq : d*d=1 := by exact (congrArg (fun x => x*d) (dinv.trans vu).symm).trans (inv_mul_cancel d)
    have dich (m : ℕ) : d^m=1 ∨ d^m=d := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]; rcases ih with e|e <;> simp [e,sq]
    rcases dich n with e|e
    · exact hu1 (hn.symm.trans e)
    · exact hv1 (mul_left_cancel (show u*v=u*1 from (e.symm.trans hn).trans (mul_one u).symm))
  let T := (fun x : G => x*u) '' (H:Set G)
  have dis : Disjoint (H:Set G) T := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨y,hy,rfl⟩
    exact no (by simpa using H.mul_mem (H.inv_mem hy) hx)
  have step (x y : G) (hy : y ∈ ({u,v}:Set G)) (hx : x ∈ (H:Set G) ∪ T) :
      x*y ∈ (H:Set G) ∪ T := by
    rcases hx with hx|⟨z,hz,rfl⟩
    · rcases (show y=u ∨ y=v from hy) with rfl|rfl
      · exact Or.inr ⟨x,hx,rfl⟩
      · exact Or.inr ⟨x*d⁻¹,H.mul_mem hx (H.inv_mem hd),by simp [dinv,mul_assoc,hu]⟩
    · rcases (show y=u ∨ y=v from hy) with rfl|rfl
      · rw [mul_assoc,hu,mul_one]; exact Or.inl hz
      · rw [mul_assoc]; exact Or.inl (H.mul_mem hz hd)
  have hk : u ∈ K := Subgroup.subset_closure (by simp)
  have hl : H ≤ K := Subgroup.zpowers_le.mpr (K.mul_mem hk (Subgroup.subset_closure (by simp)))
  have eq : (K:Set G) = (H:Set G) ∪ T := by
    apply Set.Subset.antisymm
    · intro x hx
      refine Subgroup.closure_induction_right (p:=fun x _ => x ∈ (H:Set G) ∪ T)
        (Or.inl H.one_mem) (fun x _ y hy hx => step x y hy hx) ?_ hx
      intro x _ y hy hx
      have e : y⁻¹=y := by rcases (show y=u ∨ y=v from hy) with rfl|rfl <;> assumption
      rw [e]; exact step x y hy hx
    · rintro x (hx|⟨z,hz,rfl⟩)
      · exact hl hx
      · exact K.mul_mem (hl hz) hk
  change Nat.card K = 2*orderOf d
  have hc : (H:Set G).ncard = orderOf d := by
    rw [← Nat.card_coe_set_eq]
    change Nat.card (Subgroup.zpowers d) = _
    rw [Nat.card_eq_fintype_card,Fintype.card_zpowers]
  have ht : T.ncard = (H:Set G).ncard := Set.ncard_image_of_injective _ (fun _ _ e => mul_right_cancel e)
  calc
    _ = (K:Set G).ncard := Nat.card_coe_set_eq _
    _ = _ := by rw [eq,Set.ncard_union_eq dis,ht,hc,two_mul]
end StringIP

import Core
namespace Oberwolfach
open Function
/-- The factor map restricted to its support is a permutation; its inverse
is the preceding iterate. -/
def supportMap {V I:Type*} {t E S} (D:Design V I t E S) (i:I) (ht:0<t) :
    {x:V // S i x} ≃ {x:V // S i x} where
  toFun x := ⟨D.next i x,D.closed i x x.property⟩
  invFun x := ⟨(D.next i)^[t-1] x,iterate_mem D i x.property (t-1)⟩
  left_inv x := by
    apply Subtype.ext
    change (D.next i)^[t-1] (D.next i x.val) = x.val
    rw [←Function.iterate_succ_apply,show (t-1).succ=t by omega,D.period i x.val x.property]
  right_inv x := by
    apply Subtype.ext
    change D.next i ((D.next i)^[t-1] x.val)=x.val
    rw [←Function.iterate_succ_apply' (D.next i) (t-1) x.val,show (t-1).succ=t by omega,D.period i x.val x.property]

lemma support_iter {V I:Type*} {t E S} (D:Design V I t E S) (i:I) (ht:0<t)
    (x:{x:V//S i x}) (k:ℕ) : ((supportMap D i ht)^[k] x).val=(D.next i)^[k] x.val := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; change D.next i (((supportMap D i ht)^[k] x).val)=_;rw [ih]

lemma support_exact {V I:Type*} {t E S} (D:Design V I t E S) (i:I) (ht:0<t)
    (x:{x:V//S i x}) : (supportMap D i ht)^[t] x=x ∧ ∀ k:ℕ,0<k→k<t→(supportMap D i ht)^[k] x≠x := by
  refine ⟨Subtype.ext ((support_iter D i ht x t).trans (D.period i x.val x.property)),?_⟩
  intro k hk hkt he
  exact D.least i x.val x.property k hk hkt ((support_iter D i ht x k).symm.trans (congrArg Subtype.val he))
end Oberwolfach

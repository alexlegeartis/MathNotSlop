import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Function.Iterate
open Function
namespace PhaseReturn
theorem exact_period {X : Type*} {t : ℕ} [NeZero t]
    (step : X → X) (lev : X → ZMod t) (inj : Injective step)
    (advance : ∀ x, lev (step x) = lev x + 1)
    (start : ∀ x, lev x = 0 → step^[t] x = x) (x : X) (k : ℕ) :
    step^[k] x = x ↔ t ∣ k := by
  have move (n : ℕ) : lev (step^[n] x) = lev x + (n : ZMod t) := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',advance,ih,Nat.cast_succ,add_assoc]
  constructor
  · intro h
    have e := move k
    rw [h] at e
    exact (ZMod.natCast_eq_zero_iff k t).mp (add_left_cancel (e.symm.trans (add_zero (lev x)).symm))
  · intro h
    let j := (-lev x).val
    have hj : lev (step^[j] x) = 0 := by
      rw [move]; unfold j; rw [ZMod.natCast_zmod_val,add_neg_cancel]
    have full : step^[t] x = x := by
      apply inj.iterate j
      rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply,start _ hj]
    obtain ⟨m,rfl⟩ := h
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,iterate_add_apply,full,ih]
end PhaseReturn

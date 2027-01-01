import Core
import Mathlib.Algebra.Field.ZMod
namespace Oberwolfach
def slopeA (t k : ℕ) : ZMod t := if k = 0 then 1 else (k : ZMod t)
def slopeB (t k : ℕ) : ZMod t := if k = 0 then 0 else 1

lemma slope_ne {t k : ℕ} [Fact t.Prime] (h : k < t) : slopeA t k ≠ 0 := by
  by_cases e : k = 0
  · simp [slopeA,e]
  rw [slopeA,if_neg e]
  intro he
  have hh := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt h,ZMod.val_zero] at hh
  exact e hh

lemma slope_det {t k l : ℕ} [Fact t.Prime] (hk : k < t) (hl : l < t) (hne : k ≠ l) :
    slopeA t k * slopeB t l - slopeA t l * slopeB t k ≠ 0 := by
  by_cases e : k = 0
  · have el : l ≠ 0 := by omega
    simp [slopeA,slopeB,e,el]
  by_cases f : l = 0
  · simp [slopeA,slopeB,e,f]
  simp only [slopeA,slopeB,if_neg e,if_neg f,mul_one]
  intro he
  have hh := congrArg ZMod.val (sub_eq_zero.mp he)
  rw [ZMod.val_natCast_of_lt hk,ZMod.val_natCast_of_lt hl] at hh
  exact hne hh

def localKey {a h : ℕ} : Fin a ⊕ Fin h → ℕ
  | .inl x => x.val + 1
  | .inr _ => 0
lemma local_ne {a h : ℕ} {x y : Fin a ⊕ Fin h}
    (hne : x ≠ y) (hm : (∃ i, x = Sum.inl i) ∨ (∃ i, y = Sum.inl i)) :
    localKey x ≠ localKey y := by
  cases x <;> cases y <;> simp_all [localKey, Fin.ext_iff]
end Oberwolfach

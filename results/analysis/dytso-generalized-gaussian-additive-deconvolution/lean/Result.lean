import Hadamard
import EvenCase
noncomputable section
namespace DG
/-- Full finite-order additive theorem, allowing every positive scale for unequal orders. -/
theorem no_additive (A : TailInput) (Z : FirstZeroInput) (H : HadamardInput)
    (R : PolyaInput) (S : SenoufInput) {p q b : ℝ}
    (hq : 2<q) (hpq : q≤p) (hb : 0<b) (strict : p=q → 1<b) : ¬ Additive p q b := by
  intro ha
  have hp : 2<p := hq.trans_le hpq
  obtain ⟨hm,hz⟩ := necessary (by linarith : 0<p) (by linarith : 0<q) ha
  by_cases heq : EvenOrder q
  · by_cases hep : EvenOrder p
    · exact even_obstruction S hq hpq hb strict hep heq hz
    · exact mixed_noneven_even A H R hp hq hb hep heq hz
  · by_cases eq : p=q
    · subst q
      exact equal_noneven A Z hp (strict rfl) heq hz
    · exact unequal_tail A hq (lt_of_le_of_ne hpq (Ne.symm eq)) hb heq hm
theorem no_product (A : TailInput) (Z : FirstZeroInput) (H : HadamardInput)
    (R : PolyaInput) (S : SenoufInput) {p q b : ℝ}
    (hq : 2<q) (hpq : q≤p) (hb : 0<b) (strict : p=q → 1<b) :
    ¬ ProductCF p q b := by
  intro ha
  exact no_additive A Z H R S hq hpq hb strict
    ((additive_iff_product (by linarith : 0<p) (by linarith : 0<q)).mpr ha)
end DG

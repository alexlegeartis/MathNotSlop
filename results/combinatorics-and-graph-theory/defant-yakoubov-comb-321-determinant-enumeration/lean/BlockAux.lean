import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
namespace CombAux
abbrev Picks (B L k : ℕ) := Fin B → {s : Finset (Fin L) // s.card = k}
variable {B L k : ℕ}
def concat (q : ℕ) (s : Picks B L k) (i : Fin B × Fin k) : ℕ :=
  q + i.1.val * L + ((s i.1).val.orderEmbOfFin (s i.1).property i.2).val

theorem concat_inj (q : ℕ) : Function.Injective (@concat B L k q) := by
  intro s t e
  funext b
  apply Subtype.ext
  have h : ((s b).val.orderEmbOfFin (s b).property : Fin k → Fin L) =
      ((t b).val.orderEmbOfFin (t b).property : Fin k → Fin L) := by
    funext j
    exact Fin.ext (Nat.add_left_cancel (congrFun e (b,j)))
  exact Finset.coe_injective (by
    simpa only [Finset.range_orderEmbOfFin] using congrArg Set.range h)

theorem concat_lt (q : ℕ) (s : Picks B L k) (i j : Fin B × Fin k)
    (h : i.1 < j.1 ∨ (i.1 = j.1 ∧ i.2 < j.2)) :
    concat q s i < concat q s j := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  change a < c ∨ (a = c ∧ b < d) at h
  simp only [concat]
  rcases h with h | ⟨rfl,h⟩
  · have ht := Nat.mul_le_mul_right L (show a.val + 1 ≤ c.val from h)
    rw [Nat.add_mul, one_mul] at ht
    have hl := ((s a).val.orderEmbOfFin (s a).property b).isLt
    omega
  · exact Nat.add_lt_add_left ((s a).val.orderEmbOfFin (s a).property |>.strictMono h) _

theorem count (B L M k : ℕ) :
    Fintype.card (Picks B L k × Picks B M k) =
      (L.choose k * M.choose k)^B := by
  simp only [Picks, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_finset_len, Fintype.card_fin, mul_pow]
end CombAux

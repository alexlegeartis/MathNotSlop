import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Real.Basic
namespace BKV

theorem sorted_recovery {n : ℕ} {u v : Fin n → ℝ}
    (hu : Antitone u) (hv : Antitone v)
    (h : Finset.univ.val.map u = Finset.univ.val.map v) : u = v := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at h
  exact List.ofFn_injective (List.Perm.eq_of_sortedGE hu.sortedGE_ofFn hv.sortedGE_ofFn h)

theorem param_recovery {k : ℕ} {p q : ℝ × (Fin k → ℝ)}
    (h : (Fin.cons p.1⁻¹ p.2 : Fin (k+1) → ℝ) = Fin.cons q.1⁻¹ q.2) : p = q := by
  apply Prod.ext
  · have hh := congrFun h 0
    simpa using hh
  · funext i
    simpa using congrFun h i.succ
end BKV

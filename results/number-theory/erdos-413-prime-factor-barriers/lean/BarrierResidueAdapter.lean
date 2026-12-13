import BarrierPrimeAdapter
import BarrierWindowMass
open scoped BigOperators
namespace OSP.Erdos413

def residueLabel (m r : ℕ) : Option (Fin m) :=
  if h : 0<r ∧ r≤m then some ⟨r-1, by omega⟩ else none

theorem residueLabel_eq {m r : ℕ} (j : Fin m) :
    residueLabel m r = some j ↔ r=j.val+1 := by
  unfold residueLabel
  split
  · rename_i h
    simp only [Option.some.injEq, Fin.ext_iff]
    omega
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    have hj := j.isLt
    omega

theorem primeWindow_mem_prime {ε C : ℝ} {x p : ℕ} (h : p∈primeWindow ε C x) :
    p.Prime :=
  Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp h).1

theorem count_window_residues (P : Finset ℕ) (n m : ℕ) (j : Fin m)
    (hn : m<n) (hp : ∀ p∈P,m<p) :
    (P.filter (fun p => residueLabel m (n%p)=some j)).card =
    countWindowDivisors P n (j.val+1) := by
  unfold countWindowDivisors
  congr 1
  apply Finset.filter_congr
  intro p h
  have hj : j.val+1≤m := Nat.succ_le_of_lt j.isLt
  rw [residueLabel_eq,mod_eq_iff_dvd_shift (hj.trans hn.le) (hj.trans_lt (hp p h))]

#print axioms count_window_residues
end OSP.Erdos413

import Base
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
open scoped BigOperators
namespace SP
def Q (L : ℕ) : ℕ := 2^(4*L)
def A (L j : ℕ) : ℕ := 2^(4*L+j)
def B (L j : ℕ) : ℕ := 2^(4*L-j)
def R (L j : ℕ) : Finset V :=
  (Finset.Ioc (A L j/2) (A L j)).product (Finset.Ioc (B L j/2) (B L j))
def P (L j : ℕ) : Finset V :=
  (R L j).filter (fun v : V => Nat.Coprime v.1 v.2)
end SP

import Cycle
import Mathlib.Data.ZMod.Basic
open scoped BigOperators
namespace LocalRenyi

def cycleAdj (n : ℕ) (i : ZMod n) : Finset (ZMod n) := {i+1,i-1}

theorem cycle_fractional_packing (n : ℕ) [NeZero n] (hn : 5≤n) :
    (∀ i, PerfectOn (cycleAdj n) (cycleAdj n i)) ∧
    IsGreatest {u : ℝ | ∃ a, Packing (cycleAdj n) a ∧ ∑ i,a i=u} ((n:ℝ)/2) := by
  let next : ZMod n ≃ ZMod n := Equiv.addRight 1
  have rn : ∀ i j,j∈cycleAdj n i↔j=next i ∨ j=next.symm i := by
    intro i j
    simp [cycleAdj,next,sub_eq_add_neg]
  have hn1 : (1:ZMod n)≠0 := by
    intro h
    have hd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).1 (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0<1) hd
    omega
  have hn3 : (3:ZMod n)≠0 := by
    intro h
    have hd : n ∣ 3 := (ZMod.natCast_eq_zero_iff 3 n).1 (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0<3) hd
    omega
  have h1 : ∀ i,next i≠i := by
    intro i h
    apply hn1
    exact add_left_cancel (show i+1=i+0 by simpa [next] using h)
  have h3 : ∀ i,next (next (next i))≠i := by
    intro i h
    apply hn3
    exact add_left_cancel (show i+3=i+0 by simpa [next,add_assoc,show (1:ZMod n)+1+1=3 by ring] using h)
  obtain ⟨hp,hc,hu⟩ := cycle_packing _ next rn h1 h3
  refine ⟨hp, ⟨?_,?_⟩⟩
  · refine ⟨fun _ => 1/2,hc,?_⟩
    simp [nsmul_eq_mul,ZMod.card,div_eq_mul_inv]
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := hq
    simpa [ZMod.card] using hu a ha

#print axioms cycle_fractional_packing
end LocalRenyi

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable

def Powerful (d : ℕ) : Prop :=
  ∃ (a b : ℕ), 0<a ∧ 0<b ∧ d=a^2*b^3

noncomputable def divisorProfile (D n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (D+1)).filter (fun d => Powerful d ∧ d ∣ n)).card

theorem powerful_pos {d : ℕ} (h : Powerful d) : 0 < d := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hb)

theorem divisorProfile_periodic (D n : ℕ) :
    divisorProfile D (n+D.factorial) = divisorProfile D n := by
  classical
  unfold divisorProfile
  congr 1
  apply Finset.filter_congr
  intro d hd
  constructor
  · intro ⟨hp,hdvd⟩
    have dD : d ≤ D := by have := Finset.mem_range.mp hd; omega
    exact ⟨hp, (Nat.dvd_add_iff_left (Nat.dvd_factorial (powerful_pos hp) dD)).2 hdvd⟩
  · intro ⟨hp,hdvd⟩
    have dD : d ≤ D := by have := Finset.mem_range.mp hd; omega
    exact ⟨hp, Nat.dvd_add hdvd (Nat.dvd_factorial (powerful_pos hp) dD)⟩

theorem profile_changed_implies_large_dvd {D n : ℕ} (hn : 0<n)
    (h : divisorProfile n n ≠ divisorProfile D n) :
    ∃ d, D<d ∧ d≤n ∧ Powerful d ∧ d∣n := by
  classical
  by_contra hn'
  apply h
  unfold divisorProfile
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hd,hp,hv⟩
    refine ⟨?_,hp,hv⟩
    by_contra! hD
    exact hn' ⟨d,(by omega),(by omega),hp,hv⟩
  · rintro ⟨hd,hp,hv⟩
    exact ⟨by have := Nat.le_of_dvd hn hv;omega,hp,hv⟩

theorem count_multiples (d N : ℕ) (hd : 0<d) :
    ((Finset.range N).filter (fun k => d ∣ (k+1))).card ≤ N/d := by
  calc
    _ ≤ (Finset.range (N/d)).card := by
      apply Finset.card_le_card_of_injOn (fun k => (k+1)/d-1)
      · intro k hk
        obtain ⟨hk,hv⟩ := Finset.mem_filter.mp hk
        have hN : k+1 ≤ N := by have := Finset.mem_range.mp hk;omega
        have hm : (k+1)/d ≤ N/d := Nat.div_le_div_right hN
        have hpos : 0 < (k+1)/d :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hv) hd
        change (k+1)/d-1 ∈ Finset.range (N/d)
        exact Finset.mem_range.mpr (by omega)
      · intro x hx y hy e
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        have hposx : 0 < (x+1)/d := Nat.div_pos (Nat.le_of_dvd (by omega) hx') hd
        have hposy : 0 < (y+1)/d := Nat.div_pos (Nat.le_of_dvd (by omega) hy') hd
        change (x+1)/d-1 = (y+1)/d-1 at e
        have H : (x+1)/d=(y+1)/d := by omega
        have M := congrArg (fun q => q*d) H
        rw [Nat.div_mul_cancel hx', Nat.div_mul_cancel hy'] at M
        omega
    _ = _ := Finset.card_range _

theorem tail_change_count (D N : ℕ) :
    ((Finset.range N).filter (fun k => divisorProfile (k+1) (k+1) ≠ divisorProfile D (k+1))).card
      ≤ ∑ d ∈ (Finset.range (N+1)).filter (fun j => D<j ∧ Powerful j), N/d := by
  classical
  let s := (Finset.range (N+1)).filter (fun j => D<j ∧ Powerful j)
  let A := fun d => (Finset.range N).filter (fun k => d ∣ k+1)
  have hsub : (Finset.range N).filter (fun k => divisorProfile (k+1) (k+1) ≠ divisorProfile D (k+1))
      ⊆ s.biUnion A := by
    intro k hk
    obtain ⟨hk,h⟩ := Finset.mem_filter.mp hk
    obtain ⟨d,hD,hn,hp,hv⟩ := profile_changed_implies_large_dvd (by omega) h
    have hk' := Finset.mem_range.mp hk
    exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hD,hp⟩,
      Finset.mem_filter.mpr ⟨hk,hv⟩⟩
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
  apply Finset.sum_le_sum
  intro d hd
  exact count_multiples d N (powerful_pos (Finset.mem_filter.mp hd).2.2)

#print axioms divisorProfile_periodic
#print axioms tail_change_count
end ErdosMultiplicity

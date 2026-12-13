import ProductCount

open Filter Topology
open scoped BigOperators
namespace ErdosMultiplicity

def dZero (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, n.factorization p

def preimages (y : ℕ) : Finset ℕ :=
  (Finset.range (y+1)).filter (fun n => 0<n ∧ n+dZero n=y)

theorem mem_preimages (y n : ℕ) :
    n∈preimages y ↔ 0<n ∧ n+dZero n=y := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    rcases h with ⟨hn,he⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn,he⟩

theorem preimages_card_fibre {N y : ℕ} (hy : y≤N) :
    (preimages y).card = (fibre (Finset.range N) shiftActual y).card := by
  apply Finset.card_bij (fun n _ => n-1)
  · intro n hn
    obtain ⟨hp,he⟩ := (mem_preimages y n).1 hn
    have e : n-1+1=n := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega),?_⟩
    unfold shiftActual
    rw [e,divisorProfile_product n hp]
    exact he
  · intro x hx z hz e
    have hp := ((mem_preimages y x).1 hx).1
    have hq := ((mem_preimages y z).1 hz).1
    change x-1=z-1 at e
    omega
  · intro x hx
    obtain ⟨_,he⟩ := Finset.mem_filter.mp hx
    change shiftActual x=y at he
    unfold shiftActual at he
    have e := divisorProfile_product (x+1) (by omega)
    rw [e] at he
    refine ⟨x+1,(mem_preimages y (x+1)).2 ⟨by omega,he⟩,?_⟩
    omega

noncomputable def originalFraction (k N : ℕ) : ℝ :=
    (((Finset.range N).filter (fun y => (preimages (y+1)).card=k)).card : ℝ)/N

theorem original_density_every_multiplicity (k : ℕ) :
    ∃ b : ℝ, Tendsto (originalFraction k) atTop (𝓝 b) := by
  obtain ⟨b,hb⟩ := powerful_shift_density k
  refine ⟨b,hb.congr ?_⟩
  intro N
  unfold originalFraction targetFraction levelCount
  congr 2
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro y hy
  have H := Finset.mem_range.mp hy
  rw [preimages_card_fibre (show y+1≤N by omega)]

#print axioms original_density_every_multiplicity
end ErdosMultiplicity

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace OSP.Erdos827

noncomputable section
variable {ι : Type*} [DecidableEq ι]

def heavy (S : Finset ι) (m : ι → ℝ) (δ n : ℝ) :=
  S.filter (fun i => δ*n^2 ≤ m i)

theorem heavy_from_energy (S : Finset ι) (m : ι → ℝ) {n κ δ : ℝ}
    (hn : 0 < n) (hδ : 0 ≤ δ) (hm : ∀ i ∈ S, 0 ≤ m i ∧ m i ≤ n^2)
    (hMass : ∑ i ∈ S, m i ≤ n^3)
    (hEnergy : κ*n^5 ≤ ∑ i ∈ S, (m i)^2) :
    (κ-δ)*n ≤ ((heavy S m δ n).card : ℝ) := by
  classical
  let T := heavy S m δ n
  let U := S \ T
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hUS : U ⊆ S := Finset.sdiff_subset
  have hUT : Disjoint U T := Finset.disjoint_sdiff.symm
  have hUnion : U ∪ T = S := Finset.sdiff_union_of_subset hTS
  have hU : ∑ i ∈ U, (m i)^2 ≤ (δ*n^2)*n^3 := calc
    _ ≤ ∑ i ∈ U, (δ*n^2)*m i := by
      apply Finset.sum_le_sum
      intro i hi
      have hiS := hUS hi
      have hiT := (Finset.mem_sdiff.mp hi).2
      have hi' : m i ≤ δ*n^2 := le_of_lt <|
        lt_of_not_ge (by intro h; exact hiT (Finset.mem_filter.mpr ⟨hiS,h⟩))
      nlinarith only [mul_le_mul_of_nonneg_right hi' (hm i hiS).1]
    _ ≤ (δ*n^2)*n^3 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hUS (fun i hi _ => (hm i hi).1)).trans hMass)
        (by positivity)
  have hT : ∑ i ∈ T, (m i)^2 ≤ (T.card : ℝ)*n^4 := calc
    _ ≤ ∑ _i ∈ T, n^4 := by
      apply Finset.sum_le_sum
      intro i hi
      have hh := hm i (hTS hi)
      simpa only [← pow_mul] using pow_le_pow_left₀ hh.1 hh.2 2
    _ = _ := by simp
  have hSplit := Finset.sum_union hUT (f := fun i => (m i)^2)
  rw [hUnion] at hSplit
  have h := hEnergy.trans (hSplit.trans_le (add_le_add hU hT))
  apply le_of_mul_le_mul_right _ (show 0<n^4 by positivity)
  change ((κ-δ)*n)*n^4≤(T.card:ℝ)*n^4
  linarith only [show κ*n^5-((δ*n^2)*n^3) = ((κ-δ)*n)*n^4 by ring,h]

theorem quantitative_energy_forcing {n L c K B E s : ℝ}
    (hn : 0<n) (hL : 0<L) (hc : 0<c) (hK : 0<K) (hE : 0≤E)
    (capLarge : K/c < B)
    (hLower : c*(n*L)*min B (n^5/(1+E)) ≤ s^5)
    (hUpper : s^5 ≤ K*(n*L))
    (hSize : 2*(K/c) ≤ n^5) :
    n^5 / (2*(K/c)) ≤ E := by
  have hnL : 0<n*L := mul_pos hn hL
  have hKc : 0<K/c := div_pos hK hc
  have hA : min B (n^5/(1+E)) ≤ K/c := by
    apply (le_div_iff₀ hc).2
    apply le_of_mul_le_mul_right _ hnL
    calc
      _ = c*(n*L)*min B (n^5/(1+E)) := by ring
      _ ≤ _ := hLower.trans hUpper
  have hB : n^5/(1+E) ≤ K/c := by
    by_contra! hh
    exact (not_lt_of_ge hA) (lt_min capLarge hh)
  have hC := (div_le_iff₀ (by linarith : 0<1+E)).1 hB
  apply (div_le_iff₀ (by positivity : 0<2*(K/c))).2
  nlinarith only [hC,hSize]

#print axioms heavy_from_energy
#print axioms quantitative_energy_forcing
end
end OSP.Erdos827

import SieveCount

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

def badForOddPrime (N j : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun t =>
    (2*j+3).Prime ∧ ((2*j+3)^2∣8*t+4 ∨ (2*j+3)^2∣8*t+5))

def badUnion (N J : ℕ) : Finset ℕ :=
  (Finset.range J).biUnion (badForOddPrime N)

theorem badForOddPrime_card (N j : ℕ) :
    ((badForOddPrime N j).card : ℝ) ≤
      2*((N:ℝ)*(1/(2*(j:ℝ)+3)^2)+1) := by
  let p:=2*j+3
  have hp0 : 0<(p:ℝ) := by dsimp [p];positivity
  let A := (Finset.range N).filter (fun k => p^2∣8*k+4)
  let B := (Finset.range N).filter (fun k => p^2∣8*k+5)
  by_cases hp : p.Prime
  · have sub : badForOddPrime N j ⊆ A ∪ B := by
      intro i hi
      obtain ⟨hm,_,hd⟩ := Finset.mem_filter.mp hi
      exact hd.elim (fun h => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,h⟩))
        (fun h => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,h⟩))
    have hne : p≠2 := by dsimp[p];omega
    have H₁ : A.card≤N/(p^2)+1 := affine_square_hits_card N p 4 hp hne
    have H₂ : B.card≤N/(p^2)+1 := affine_square_hits_card N p 5 hp hne
    have hI := (Finset.card_le_card sub).trans (Finset.card_union_le A B)
    have hR : ((badForOddPrime N j).card:ℝ) ≤ 2*((↑(N/(p^2):ℕ):ℝ)+1) := by
      exact_mod_cast (show (badForOddPrime N j).card≤2*(N/(p^2)+1) by omega)
    have hq : (0:ℝ)<(p:ℝ)^2 := by positivity
    have hs : (↑(N/(p^2):ℕ):ℝ)*(p:ℝ)^2≤N := by
      exact_mod_cast Nat.div_mul_le_self N (p^2)
    have hR' := (le_div_iff₀ hq).2 hs
    have e : (p:ℝ)=2*(j:ℝ)+3 := by dsimp[p]; push_cast; ring
    rw [←e, mul_one_div]
    linarith
  · have he : badForOddPrime N j=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hp (Finset.mem_filter.mp hy).2.1
    rw [he,Finset.card_empty,Nat.cast_zero]
    positivity

theorem badUnion_card (N J : ℕ) :
    ((badUnion N J).card:ℝ)≤(N:ℝ)/2+2*(J:ℝ) := by
  have H : ((badUnion N J).card:ℝ) ≤ ∑ j∈Finset.range J, ((badForOddPrime N j).card:ℝ) := by
    exact_mod_cast (show (badUnion N J).card ≤ ∑ j∈Finset.range J,(badForOddPrime N j).card from
      Finset.card_biUnion_le)
  have H2 := Finset.sum_le_sum (s:=Finset.range J) (fun j _ => badForOddPrime_card N j)
  simp_rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum] at H2
  simp at H2
  have hp := mul_le_mul_of_nonneg_left (odds_reciprocal_tail_bound J) (show (0:ℝ)≤N by positivity)
  simp only [one_div] at hp
  linarith

#print axioms badUnion_card
end ErdosMultiplicity

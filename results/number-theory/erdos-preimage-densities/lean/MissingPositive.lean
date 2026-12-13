import SieveUnion
import MeanTotal

open Filter Topology
open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem good_progression_collision {M t : ℕ} (ht : t<M^2)
    (hg : t∉badUnion (M^2) (3*M+2)) :
    2≤(preimages (8*t+6)).card := by
  have hm : (8*t+4)%8=4 := by omega
  have h := collision_of_odd_square_exclusion hm ?_
  · simpa only [Nat.add_assoc,show 4+2=6 by decide] using h
  · intro p hp hne
    have H (hp' : p^2∣8*t+4 ∨ p^2∣8*t+5) : False := by
      have hpbd : p^2≤8*t+5 := by
        rcases hp' with h|h
        · exact (Nat.le_of_dvd (by omega) h).trans (by omega)
        · exact Nat.le_of_dvd (by omega) h
      have bound : p<3*M+2 := by
        by_contra! h
        have hsq := Nat.pow_le_pow_left h 2
        nlinarith
      obtain ⟨k,hk⟩ := hp.odd_of_ne_two hne
      have hp3 : 3≤p := by have := hp.two_le;omega
      let j := k-1
      have he : p=2*j+3 := by dsimp[j];omega
      have hj : j<3*M+2 := by dsimp[j];omega
      apply hg
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,by rw [←he]; exact ⟨hp,hp'⟩⟩⟩
    exact ⟨fun h => H (Or.inl h),fun h => H (Or.inr h)⟩

theorem missing_lower_subsequence (M : ℕ) :
    ((M:ℝ)^2/2 - 2*(3*(M:ℝ)+2))/(8*(M:ℝ)^2+6) ≤ originalFraction 0 (8*M^2+6) := by
  let N := 8*M^2+6
  let S := Finset.range N
  let T := S.image Nat.succ
  let G := (Finset.range (M^2)) \ badUnion (M^2) (3*M+2)
  let A := T.filter (fun y=>2≤(fibre S shiftActual y).card)
  let Z := T.filter (fun y=>(fibre S shiftActual y).card=0)
  have hc : G.card≤A.card := by
    apply Finset.card_le_card_of_injOn (fun t => 8*t+6)
    · intro t ht
      obtain ⟨ht,hg⟩ := Finset.mem_sdiff.mp ht
      have hw : t<M^2 := Finset.mem_range.mp ht
      have hm : 8*t+6≤N := by dsimp[N];omega
      apply Finset.mem_filter.mpr
      change (8*t+6) ∈ T ∧ 2≤(fibre S shiftActual (8*t+6)).card
      refine ⟨Finset.mem_image.mpr ⟨8*t+5,Finset.mem_range.mpr (by omega),by omega⟩,?_⟩
      change 2≤(fibre (Finset.range N) shiftActual (8*t+6)).card
      rw [←preimages_card_fibre hm]
      exact good_progression_collision hw hg
    · intro u hu v hv e
      change 8*u+6=8*v+6 at e
      omega
  have hs : S.card ≤ T.card := by rw [Finset.card_image_of_injective _ Nat.succ_injective]
  have hAZ : A.card≤Z.card := missing_ge_collisions S T shiftActual hs
  have hZ : (Z.card:ℝ)/(N:ℝ)=originalFraction 0 N := by
    unfold originalFraction
    congr 2
    have h := levelCount_eq_succImage shiftActual 0 N
    unfold levelCount at h
    rw [←h]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro y hy
    have H := Finset.mem_range.mp hy
    rw [preimages_card_fibre (show y+1≤N by omega)]
  have hb : badUnion (M^2) (3*M+2) ⊆ Finset.range (M^2) := by
    intro y hy
    obtain ⟨j,_,H⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_filter.mp H).1
  have hG : G.card+(badUnion (M^2) (3*M+2)).card=M^2 := by
    have H := Finset.card_sdiff_add_card_eq_card hb
    simpa [G] using H
  have hR : (G.card:ℝ)+((badUnion (M^2) (3*M+2)).card:ℝ) = (M:ℝ)^2 := by exact_mod_cast hG
  have hU := badUnion_card (M^2) (3*M+2)
  push_cast at hU
  have hGC : (G.card:ℝ)≤Z.card := by exact_mod_cast hc.trans hAZ
  have hnum : (M:ℝ)^2/2-2*(3*(M:ℝ)+2)≤Z.card := by linarith
  have hp : (0:ℝ)<N := by
    dsimp[N];push_cast;positivity
  have hfinal := div_le_div_of_nonneg_right hnum hp.le
  rw [hZ] at hfinal
  simpa [N] using hfinal

#print axioms missing_lower_subsequence
end ErdosMultiplicity

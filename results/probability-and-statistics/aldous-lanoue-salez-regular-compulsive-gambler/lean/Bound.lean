import Source
open Filter Topology
namespace ALS

theorem constant_exact : C/2 = (88606906433:ℝ)/41489280000 := by
  unfold C baseLim gainLim
  rw [rootMean_eq]
  norm_num [Finset.sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,q,p]

theorem improves_old : (4468600519800:ℝ)/(2*(2:ℝ)^20*1000000)<C/2 := by
  rw [constant_exact]
  norm_num

theorem liminf_bound (S : SourceCG) :
    ENNReal.ofReal (C/2)≤liminf (fun r:ℕ=>ENNReal.ofReal ((r:ℝ)*aStar S r)) atTop := by
  let L := liminf (fun r:ℕ=>ENNReal.ofReal ((r:ℝ)*aStar S r)) atTop
  change ENNReal.ofReal (C/2)≤L
  by_cases ht : L=⊤
  · rw [ht]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal ht]
  by_contra hn
  let d := (L.toReal + C/2)/2
  have hd : d<C/2 := by dsimp [d]; push_neg at hn; linarith
  have hd' : L.toReal<d := by dsimp [d]; push_neg at hn; linarith
  have he : ENNReal.ofReal d≤L := by
    apply le_liminf_of_le
    · use ⊤
      intro b hb
      exact le_top
    · 
      exact (source_eventual S d hd).mono (fun r hr=>ENNReal.ofReal_le_ofReal hr)
  rw [ENNReal.ofReal_le_iff_le_toReal ht] at he
  exact (not_lt_of_ge he) hd'

end ALS

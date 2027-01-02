import TopologyBase
import Mathlib.Analysis.Calculus.Deriv.Slope
namespace Langi.Data
open Filter Set Topology
variable (D : Data)
lemma line_derivative {x : V} (hx : x ≠ 0) (d : V) :
    HasDerivAt (fun t : ℝ => D.F (x+t • d)) (dot (D.g x) d) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  let a := dot (D.g x) d
  let b := fun t : ℝ => dot (D.g (x+t • d)) d
  have h : Tendsto (fun t : ℝ => x+t • d) (𝓝[≠] 0) (𝓝 x) := by
    have h0 : Continuous (fun t : ℝ => x+t • d) := by fun_prop
    simpa using ((h0.continuousAt (x := 0)).continuousWithinAt
      (s := ({0}ᶜ : Set ℝ))).tendsto
  have hb : Tendsto b (𝓝[≠] 0) (𝓝 a) := by
    have hg : Tendsto (fun t : ℝ => D.g (x+t•d)) (𝓝[≠] 0) (𝓝 (D.g x)) := by
      simpa only [Function.comp_def] using (D.g_cont_at hx).tendsto.comp h
    unfold b a dot
    exact (hg.fst_nhds.mul tendsto_const_nhds).add (hg.snd_nhds.mul tendsto_const_nhds)
  have hc : Tendsto (fun _ : ℝ => a) (𝓝[≠] 0) (𝓝 a) := tendsto_const_nhds
  have lo : Tendsto (fun t => min a (b t)) (𝓝[≠] 0) (𝓝 a) := by simpa using hc.min hb
  have hi : Tendsto (fun t => max a (b t)) (𝓝[≠] 0) (𝓝 a) := by simpa using hc.max hb
  have both : ∀ᶠ t : ℝ in 𝓝[≠] 0, min a (b t) ≤ slope (fun s : ℝ => D.F (x+s • d)) 0 t ∧
      slope (fun s : ℝ => D.F (x+s • d)) 0 t ≤ max a (b t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ne : t ≠ 0 := ht
    have l := D.le x (x+t • d)
    rw [dot_add,D.self,dot_smul] at l
    have u := D.le (x+t • d) x
    have e := D.self (x+t • d)
    conv_lhs at e => rw [dot_add,dot_smul]
    rw [slope_def_field,zero_smul,add_zero,sub_zero]
    unfold a b
    rcases lt_or_gt_of_ne ne with hn|hp
    · exact ⟨le_trans (min_le_right _ _) ((le_div_iff_of_neg hn).mpr (by linarith)),
        le_trans ((div_le_iff_of_neg hn).mpr (by linarith)) (le_max_left _ _)⟩
    · exact ⟨le_trans (min_le_left _ _) ((le_div_iff₀ hp).mpr (by linarith)),
        le_trans ((div_le_iff₀ hp).mpr (by linarith)) (le_max_right _ _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi (both.mono fun _ h => h.1)
    (both.mono fun _ h => h.2)
end Langi.Data

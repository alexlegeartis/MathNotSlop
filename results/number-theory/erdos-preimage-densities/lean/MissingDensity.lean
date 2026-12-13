import MissingPositive

open Filter Topology
namespace ErdosMultiplicity
set_option maxHeartbeats 1500000

theorem betaZero_lower (b : ℝ) (hb : Tendsto (originalFraction 0) atTop (𝓝 b)) :
    1/16 ≤ b := by
  let f := fun M : ℕ => 8*M^2+6
  have hf : Tendsto f atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    dsimp [f]
    have hn : n≤n*n := Nat.le_mul_self n
    nlinarith
  have h := hb.comp hf
  let invN := fun n : ℕ => (n:ℝ)⁻¹
  have hi : Tendsto invN atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h₂ := hi.mul hi
  have hnum := (tendsto_const_nhds.sub (hi.const_mul (6:ℝ)) (a := (1/2:ℝ))).sub (h₂.const_mul (4:ℝ))
  have hden := tendsto_const_nhds.add (h₂.const_mul (6:ℝ)) (a := (8:ℝ))
  have htt := hnum.div hden (by norm_num)
  have he := le_of_tendsto_of_tendsto htt h ?_
  · norm_num at he ⊢
    exact he
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    change ((1/2:ℝ)-6*invN N-4*(invN N*invN N))/(8+6*(invN N*invN N)) ≤ originalFraction 0 (f N)
    have H := missing_lower_subsequence N
    have H' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    rw [show ((1/2:ℝ)-6*invN N-4*(invN N*invN N))/(8+6*(invN N*invN N)) =
       ((N:ℝ)^2/2-2*(3*(N:ℝ)+2))/(8*(N:ℝ)^2+6) by
           dsimp [invN];field_simp; ring]
    exact H

theorem original_density_and_missing :
    ∃ β : ℕ → ℝ, (∀ k, Tendsto (originalFraction k) atTop (𝓝 (β k))) ∧
      (∀ k, 0≤β k) ∧ HasSum β 1 ∧ HasSum (fun k : ℕ => (k:ℝ)*β k) 1 ∧ 1/16≤β 0 := by
  obtain ⟨β,hβ,nonneg,hs,hm⟩ := original_density_mean_one
  exact ⟨β,hβ,nonneg,hs,hm,betaZero_lower _ (hβ 0)⟩

#print axioms original_density_and_missing
end ErdosMultiplicity

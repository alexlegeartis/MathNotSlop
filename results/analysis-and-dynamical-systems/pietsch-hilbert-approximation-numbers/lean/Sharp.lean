import Identity
import Decay

namespace Pietsch
noncomputable section
open Filter Topology
universe u

variable {𝕜 : Type u}[RCLike 𝕜]
variable {X Y : Type u}[NormedAddCommGroup X][NormedSpace 𝕜 X]
  [NormedAddCommGroup Y][NormedSpace 𝕜 Y]

/-- The displayed comparison of the pinned note, for its entire range α>0.
The sharper small-α comparison is power_decay_small. -/
theorem power_decay (S:X→L[𝕜] Y)(prior:UllrichBound S){α:ℝ}
    (ha:0<α)(n:ℕ):
    app S n≤Real.exp α*((n:ℝ)+1)^(1-α)*weightedMax S α n:=by
  by_cases H:1≤α
  · exact power_decay_large S prior H n
  have K:1≤((n:ℝ)+1)^(1-α):=Real.one_le_rpow (by exact le_add_of_nonneg_left (Nat.cast_nonneg n)) (by linarith)
  have E:1≤Real.exp α:=Real.one_le_exp_iff.mpr ha.le
  have A:1≤Real.exp α*((n:ℝ)+1)^(1-α):=by
    calc
      1=1*1:=by ring
      _≤_:=mul_le_mul E K zero_le_one (Real.exp_pos _).le
  refine (power_decay_small S prior ha (lt_of_not_ge H) n).trans ?_
  simpa using mul_le_mul_of_nonneg_right A (weightedMax_nonneg S α n)

lemma weightedMax_J_bound (prior:KnownJHilbert 𝕜)(α:ℝ)(n:ℕ):
    weightedMax (J 𝕜) α n≤((n:ℝ)+1)^(max 0 (α-1)):=by
  apply csSup_le (Set.range_nonempty _)
  rintro r ⟨i,rfl⟩
  let k:ℝ:=(i.val:ℝ)+1
  let j:ℝ:=(n:ℝ)+1
  have hk:0<k:=by dsimp [k];positivity
  have hk1:1≤k:=by dsimp [k];exact le_add_of_nonneg_left (Nat.cast_nonneg i.val)
  
  have hkj:k≤j:=by
    dsimp [k,j]
    exact add_le_add_left (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt) 1
  change k^α*hilb (J 𝕜) i.val≤j^(max 0 (α-1))
  rw [J_hilbert_exact prior]
  change k^α*(1/k)≤j^(max 0 (α-1))
  have E:k^α*(1/k)=k^(α-1):=by rw [Real.rpow_sub hk,Real.rpow_one];ring
  rw [E]
  by_cases H:α≤1
  · rw [max_eq_left (sub_nonpos.mpr H),Real.rpow_zero]
    simpa using Real.rpow_le_rpow_of_exponent_le hk1 (sub_nonpos.mpr H)
  · rw [max_eq_right (by linarith)]
    exact Real.rpow_le_rpow hk.le hkj (by linarith)

lemma loss_obstruction {β γ C : ℝ} (h : β < γ)
    (bound : ∀ n : ℕ, (1:ℝ)/2 ≤ C * ((n:ℝ)+1)^(β-γ)) : False := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    exact le_add_of_nonneg_right zero_le_one
  have hp : Tendsto (fun n : ℕ => ((n:ℝ)+1)^(β-γ)) atTop (𝓝 0) := by
    rw [show β-γ = -(γ-β) by linarith]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp hn
  have hx := le_of_tendsto_of_tendsto tendsto_const_nhds (hp.const_mul C) (Eventually.of_forall bound)
  rw [mul_zero] at hx
  linarith

/-- Sharp loss min(α,1), with the same fixed actual infinite operator J.
No uniform constant C can permit any smaller exponent β; this even
allows C to depend on α and the particular operator J. -/
theorem sharp_loss (prior:KnownJHilbert 𝕜){α β:ℝ}(ha:0<α)
    (hb:β<min α 1)(C:ℝ):
    ∃n:ℕ,C*((n:ℝ)+1)^(β-α)*weightedMax (J 𝕜) α n<app (J 𝕜) n:=by
  by_contra! h
  by_cases c0:0≤C
  · apply loss_obstruction hb (C:=C)
    intro n
    let j:ℝ:=(n:ℝ)+1
    have H:0<j:=by dsimp [j];positivity
    have L:β-α+max 0 (α-1)=β-min α 1:=by
      rcases le_total α 1 with hα|hα
      · rw [min_eq_left hα,max_eq_left (sub_nonpos.mpr hα)];ring
      · rw [min_eq_right hα,max_eq_right (sub_nonneg.mpr hα)];ring
    calc
      _≤app (J 𝕜) n:=J_app_half n
      _≤C*j^(β-α)*weightedMax (J 𝕜) α n:=h n
      _≤C*j^(β-α)*j^(max 0 (α-1)):=mul_le_mul_of_nonneg_left
        (weightedMax_J_bound prior α n) (mul_nonneg c0 (Real.rpow_nonneg H.le _))
      _=C*j^(β-min α 1):=by
        rw [mul_assoc,←Real.rpow_add H,L]
  · have K:app (J 𝕜) 0≤C*((0:ℝ)+1)^(β-α)*weightedMax (J 𝕜) α 0:=by simpa using h 0
    have A:0≤weightedMax (J 𝕜) α 0:=weightedMax_nonneg _ _ _
    have E: C * ((0:ℝ)+1)^(β-α)*weightedMax (J 𝕜) α 0≤0:=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge c0) (Real.rpow_nonneg (by positivity) _)) A
    have L:=J_app_half (𝕜:=𝕜) 0
    have Z:=K.trans E
    linarith

end
end Pietsch

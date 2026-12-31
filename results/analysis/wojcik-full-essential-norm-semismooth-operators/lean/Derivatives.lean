import Diagonal
import Mathlib.Analysis.Convex.Deriv

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Set Filter Topology
namespace Wojcik
variable (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The unscaled difference quotient along real perturbations, including for complex spaces. -/
noncomputable def rawSlope (x y : X) (t : ℝ) : ℝ :=
  (‖x+(algebraMap ℝ 𝕜 t)•y‖-‖x‖)/t

theorem convex_norm_line (x y : X) :
    ConvexOn ℝ univ (fun t : ℝ=>‖x+(algebraMap ℝ 𝕜 t)•y‖) := by
  refine ⟨convex_univ,?_⟩
  intro u hu v hv a b ha hb hab
  let α := algebraMap ℝ 𝕜 a
  let β := algebraMap ℝ 𝕜 b
  let p := algebraMap ℝ 𝕜 u
  let q := algebraMap ℝ 𝕜 v
  have hsum : α+β=1 := by dsimp [α,β]; rw [← map_add,hab,map_one]
  have he : x+(algebraMap ℝ 𝕜 (a*u+b*v))•y =
      α • (x+p•y)+β • (x+q•y) := by
    rw [map_add,map_mul,map_mul,add_smul]
    change x+((α*p)•y+(β*q)•y) = _
    rw [←add_assoc]
    rw [smul_add,smul_add,smul_smul,smul_smul]
    calc
      x+(α*p)•y+(β*q)•y = (α+β)•x+(α*p)•y+(β*q)•y := by rw [hsum,one_smul]
      _ = _ := by rw [add_smul]; abel
  change ‖x+(algebraMap ℝ 𝕜 (a*u+b*v))•y‖≤a*‖x+p•y‖+b*‖x+q•y‖
  rw [he]
  calc
    _ ≤ ‖α • (x+p•y)‖+‖β • (x+q•y)‖ := norm_add_le _ _
    _ = _ := by dsimp [α,β]; simp only [norm_smul,norm_algebraMap',Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]

theorem rawPlus_exists (x y : X) :
    ∃ r : ℝ, Tendsto (rawSlope 𝕜 x y) (𝓝[>] (0:ℝ)) (𝓝 r) := by
  have h := (convex_norm_line 𝕜 x y).hasDerivWithinAt_sInf_slope_of_mem_interior
    (x:=(0:ℝ)) (by simp)
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ)∉Ioi (0:ℝ))).mp h
  refine ⟨sInf (slope (fun t : ℝ=>‖x+(algebraMap ℝ 𝕜 t)•y‖) 0 '' {t | t∈univ ∧ 0<t}),?_⟩
  unfold rawSlope
  simpa only [slope_fun_def_field,sub_zero,map_zero,zero_smul,add_zero] using hh

theorem rawMinus_exists (x y : X) :
    ∃ r : ℝ, Tendsto (rawSlope 𝕜 x y) (𝓝[<] (0:ℝ)) (𝓝 r) := by
  have h := (convex_norm_line 𝕜 x y).hasDerivWithinAt_sSup_slope_of_mem_interior
    (x:=(0:ℝ)) (by simp)
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ)∉Iio (0:ℝ))).mp h
  refine ⟨sSup (slope (fun t : ℝ=>‖x+(algebraMap ℝ 𝕜 t)•y‖) 0 '' {t | t∈univ ∧ t<0}),?_⟩
  unfold rawSlope
  simpa only [slope_fun_def_field,sub_zero,map_zero,zero_smul,add_zero] using hh

noncomputable def rawPlus (x y : X) : ℝ := Classical.choose (rawPlus_exists 𝕜 x y)
noncomputable def rawMinus (x y : X) : ℝ := Classical.choose (rawMinus_exists 𝕜 x y)

theorem rawPlus_tendsto (x y : X) :
    Tendsto (rawSlope 𝕜 x y) (𝓝[>] (0:ℝ)) (𝓝 (rawPlus 𝕜 x y)) :=
  Classical.choose_spec (rawPlus_exists 𝕜 x y)

theorem rawMinus_tendsto (x y : X) :
    Tendsto (rawSlope 𝕜 x y) (𝓝[<] (0:ℝ)) (𝓝 (rawMinus 𝕜 x y)) :=
  Classical.choose_spec (rawMinus_exists 𝕜 x y)

theorem rawPlus_eq (x y : X) {r : ℝ}
    (h : Tendsto (rawSlope 𝕜 x y) (𝓝[>] (0:ℝ)) (𝓝 r)) : rawPlus 𝕜 x y=r :=
  tendsto_nhds_unique (rawPlus_tendsto 𝕜 x y) h

theorem rawMinus_eq (x y : X) {r : ℝ}
    (h : Tendsto (rawSlope 𝕜 x y) (𝓝[<] (0:ℝ)) (𝓝 r)) : rawMinus 𝕜 x y=r :=
  tendsto_nhds_unique (rawMinus_tendsto 𝕜 x y) h

/-- Wójcik's plus and minus norm derivatives, with the factor ‖x‖ outside the limit. -/
noncomputable def rhoPlus (x y : X) : ℝ := ‖x‖*rawPlus 𝕜 x y
noncomputable def rhoMinus (x y : X) : ℝ := ‖x‖*rawMinus 𝕜 x y
noncomputable def rho (x y : X) : ℝ := (rhoPlus 𝕜 x y+rhoMinus 𝕜 x y)/2

def SemiSmooth (x : X) : Prop :=
  ∀ y z : X, rho 𝕜 x (y+z)=rho 𝕜 x y+rho 𝕜 x z

theorem zero_semismooth : SemiSmooth 𝕜 (0 : X) := by
  intro y z
  simp [rho,rhoPlus,rhoMinus]

theorem rawPlus_linear_branch (x y : X) (ε d : ℝ) (hε : 0<ε)
    (h : ∀ t, 0<t→t<ε→‖x+(algebraMap ℝ 𝕜 t)•y‖=‖x‖+d*t) :
    rawPlus 𝕜 x y=d := by
  have he : rawSlope 𝕜 x y =ᶠ[𝓝[>] (0:ℝ)] (fun _=>d) := by
    have H₁ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
    have H₂ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t<ε := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)
    filter_upwards [H₁,H₂] with t ht htε
    unfold rawSlope
    rw [h t ht htε]
    field_simp [ne_of_gt ht] <;> ring
  exact rawPlus_eq 𝕜 x y ((tendsto_congr' he).mpr tendsto_const_nhds)

theorem rawMinus_linear_branch (x y : X) (ε d : ℝ) (hε : 0<ε)
    (h : ∀ t, -ε<t→t<0→‖x+(algebraMap ℝ 𝕜 t)•y‖=‖x‖+d*t) :
    rawMinus 𝕜 x y=d := by
  have he : rawSlope 𝕜 x y =ᶠ[𝓝[<] (0:ℝ)] (fun _=>d) := by
    have H₁ : ∀ᶠ t : ℝ in 𝓝[<] (0:ℝ), t<0 := self_mem_nhdsWithin
    have H₂ : ∀ᶠ t : ℝ in 𝓝[<] (0:ℝ), -ε<t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : -ε<0))
    filter_upwards [H₁,H₂] with t ht htε
    unfold rawSlope
    rw [h t htε ht]
    field_simp [ne_of_lt ht] <;> ring
  exact rawMinus_eq 𝕜 x y ((tendsto_congr' he).mpr tendsto_const_nhds)

end Wojcik


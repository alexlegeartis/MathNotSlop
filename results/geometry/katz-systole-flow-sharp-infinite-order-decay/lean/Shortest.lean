module

public import Systole
public import Frame

@[expose] public section

/-! A length minimizer need not have constant speed. A quantitative estimate
forces the spherical part of every such parametrization to be constant. -/
noncomputable section
open Set Real Filter Topology intervalIntegral
namespace Katz
variable {m d : ℕ} {G : Model m d}

def horizontalSq (x : State m d) := (∑ j, ‖x.dz j‖^2) + (∑ i, x.dw i^2)

lemma horizontal_form (G : Model m d) : SpeedForm G horizontalSq where
  cont c := c.hc.continuousOn
  pos c s _ := c.h_nonneg s
  hom c s _ a := by
    simp only [horizontalSq, State.rescale, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← Finset.mul_sum, mul_add]

namespace Lift
variable (c : Lift G)

lemma horizontal_change (r : Clock) :
    length horizontalSq (c.change r) = length horizontalSq c := by
  have h := integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
    (fun x _ ↦ r.diff x) r.dc.continuousOn c.hc.sqrt
  rw [r.zero, r.one] at h
  refine Eq.trans (integral_congr ?_) h
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  have hd : 0 ≤ r.d s := (r.diff s).deriv ▸ r.f.monotone.deriv_nonneg
  change √(horizontalSq ((c.state (r.f s)).rescale (r.d s))) = √(c.h (r.f s)) * r.d s
  rw [(horizontal_form G).hom c _ (r.maps hs), sqrt_mul (sq_nonneg _), sqrt_sq hd, mul_comm]
  rfl

/-- Quantitative rigidity for arbitrary parametrizations. -/
theorem length_deficit :
    (length horizontalSq c ^ 2)^2 ≤ (length (stateMetric G) c ^ 2 - 1) *
      (1 + length horizontalSq c ^ 2) := by
  let L := length (stateMetric G) c
  have hi : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := ((hi.const_add L).pow 2)
  have hl := (ht.sub_const 1).mul_const (1 + length horizontalSq c ^ 2)
  rw [add_zero] at hl
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨r,hr⟩ := reparam_energy (metric_speed G) c (ε := ε) he
  have hE : (c.change r).E ≤ (L+ε)^2 := (c.change r).energy_eq.symm.le.trans hr
  have hH : (length horizontalSq c)^2 ≤ (c.change r).H := by
    rw [← c.horizontal_change r]
    exact length_sq_le (horizontal_form G) (c.change r)
  let P := length horizontalSq c ^ 2
  let H := (c.change r).H
  have hp : 0 ≤ P := sq_nonneg _
  have hh : 0 ≤ H := (c.change r).H_nonneg
  have cross : P^2 * (1+H) ≤ H^2 * (1+P) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hH)
      (show 0 ≤ P + H + P*H by positivity)]
  have h₁ : 0 < 1 + H := by linarith
  apply le_of_mul_le_mul_right _ h₁
  refine cross.trans ?_
  have hx := (c.change r).deficit.trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hE 1) h₁.le)
  exact (mul_le_mul_of_nonneg_right hx (show 0 ≤ 1 + P by positivity)).trans_eq
    (by dsimp [H,P]; ring)

/-- Replace only the height by the linear path with the same endpoints. -/
def linearHeight : Lift G :=
  { c with
    τ := fun s ↦ c.τ 0 + s * c.k
    v := fun _ ↦ c.k
    τder := fun s ↦ by
      simpa using ((hasDerivAt_id' s).mul_const (c.k : ℝ)).const_add (c.τ 0)
    vc := continuous_const
    winding := by simp }

theorem straight_min (he : length (stateMetric G) c = 1) : c.linearHeight.E = 1 := by
  have hk : c.k = 1 ∨ c.k = -1 := by
    obtain ⟨r, hr⟩ := reparam_energy (metric_speed G) c (ε := 1/4) (by norm_num)
    change (∫ s in (0 : ℝ)..1, (c.change r).speedSq s) ≤ _ at hr
    rw [he, energy_eq, E] at hr
    by_contra hn
    linarith [(c.change r).multi hn, (c.change r).H_nonneg]
  have ht := c.length_deficit
  rw [he, one_pow, sub_self, zero_mul] at ht
  have hz := sq_eq_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg _)))
  have hH : c.linearHeight.H = 0 := by
    have h (s) (hs : s ∈ Icc (0 : ℝ) 1) : c.h s = 0 :=
      (sqrt_eq_zero (c.h_nonneg s)).mp (zero_integral c.hc.sqrt (fun _ ↦ sqrt_nonneg _) hz hs)
    change (∫ s in (0 : ℝ)..1, c.h s) = 0
    simpa using integral_congr (a := (0 : ℝ)) (b := 1) (f := c.h) (g := fun _ ↦ 0)
      (μ := MeasureTheory.volume) (by rw [uIcc_of_le zero_le_one]; exact h)
  have hV : c.linearHeight.V ≤ 1 := by
    have hb (s) (_ : s ∈ Icc (0 : ℝ) 1) : c.linearHeight.vert s ≤ 1 := by
      rw [vert, div_le_iff₀ (c.linearHeight.den s), one_mul]
      change (c.k : ℝ)^2 ≤ 1 + c.u s
      rcases hk with h|h <;> simp [h, c.u_nonneg s]
    simpa [V] using integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      (c.linearHeight.vertc.intervalIntegrable 0 1) intervalIntegrable_const hb
  refine le_antisymm ?_ c.linearHeight.unit
  rw [E, hH, zero_add]
  exact hV

theorem shortest (he : length (stateMetric G) c = 1) :
    (c.k = 1 ∨ c.k = -1) ∧
    (∀ a : FundamentalGroup Circle1 ↑(c.τ 0), ∃ n : ℤ, c.circleClass ^ n = a) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, (∀ j, c.z j s = c.z j 0) ∧ (∀ j, c.w j s = c.w j 0) ∧
      (∀ j, G.θ j ≠ 0 → c.z j s = 0) := by
  have e := c.straight_min he
  have h := c.linearHeight.vertical_of_min e
  refine ⟨h.1, c.generator_of_unit h.1, fun s hs ↦ ?_⟩
  have hp := c.linearHeight.coordinates e hs
  exact ⟨hp.1,hp.2.1,(h.2 s hs).2.2.1⟩

end Lift
end Katz

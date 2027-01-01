import Anchors
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace Steinwart
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Cone (B : Set E) : Set E := {x | ∃ b ∈ B, ∃ t : ℝ, 0 ≤ t ∧ x = t • b}

/-- Exact cone-decomposition and density hypotheses B3, B4. -/
def ConeBound (B : Set E) (C : ℝ) : Prop :=
  ∀ x ∈ (Submodule.span ℝ B : Set E), ∃ u ∈ Cone B, ∃ v ∈ Cone B,
    x = u - v ∧ ‖u‖ + ‖v‖ ≤ C * ‖x‖

namespace Family
variable (D : Family E) (m p : E)
variable (hm : m ∈ D.B) (hp : p ∈ D.B)
variable (hlo : ∀ r ∈ D.J, D.G m < r) (hhi : ∀ r ∈ D.J, r < D.G p)

include hm hp hlo hhi in
theorem cone_bound (a b : ℝ) (ha : a ∈ D.J) (hb : b ∈ D.J)
    (r : ℝ) (hr : r ∈ D.J) (har : a ≤ r) (hrb : r ≤ b)
    (x : E) (hx : x ∈ Cone D.B) :
    ‖D.K m r x‖ ≤ (‖D.K m a‖ + D.gamma m p a * ‖D.L p b‖) * ‖x‖ := by
  obtain ⟨y, hy, t, ht, rfl⟩ := hx
  have hpmon := (D.K_part m hm hlo y hy).2 ha hr har
  have hnmon := (D.L_part p hp hhi y hy).2 hr hb hrb
  have hgmon := (D.gamma_regular m p hm hp hlo hhi).2 ha hr har
  have hga := (D.gamma_pos m p hm hp hlo hhi a ha).le
  have hgr := (D.gamma_pos m p hm hp hlo hhi r hr).le
  have hpa : max (D.K m a y) 0 ≤ ‖D.K m a‖ * ‖y‖ := by
    exact max_le (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using (D.K m a).le_opNorm y)) (by positivity)
  have hnb : max (-D.L p b y) 0 ≤ ‖D.L p b‖ * ‖y‖ := by
    exact max_le (le_trans (neg_le_abs _) (by simpa [Real.norm_eq_abs] using (D.L p b).le_opNorm y)) (by positivity)
  have h₁ := hpmon.trans hpa
  have h₂ : D.gamma m p r * max (-D.L p r y) 0 ≤ D.gamma m p a * (‖D.L p b‖ * ‖y‖) :=
    mul_le_mul hgmon (hnmon.trans hnb) (le_max_right _ _) hga
  have h₃ : ‖D.K m r y‖ ≤ (‖D.K m a‖ + D.gamma m p a * ‖D.L p b‖) * ‖y‖ := by
    rw [D.split m p hm hp hlo hhi r hr y, Real.norm_eq_abs, abs_le]
    constructor
    · nlinarith [show 0 ≤ max (D.K m r y) 0 from le_max_right _ _,
        show 0 ≤ ‖D.K m a‖ * ‖y‖ from by positivity]
    · nlinarith [show 0 ≤ D.gamma m p r * max (-D.L p r y) 0 from mul_nonneg hgr (le_max_right _ _),
        show 0 ≤ D.gamma m p a * (‖D.L p b‖ * ‖y‖) from by positivity]
  rw [map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  calc
    t * ‖D.K m r y‖ ≤ t * ((‖D.K m a‖ + D.gamma m p a * ‖D.L p b‖) * ‖y‖) :=
      mul_le_mul_of_nonneg_left h₃ ht
    _ = _ := by ring

include hm hp hlo hhi in
theorem uniform_bound (a b : ℝ) (ha : a ∈ D.J) (hb : b ∈ D.J)
    (C : ℝ) (hC : 0 ≤ C) (hcone : ConeBound D.B C)
    (hdense : Dense (Submodule.span ℝ D.B : Set E))
    (r : ℝ) (hr : r ∈ D.J) (har : a ≤ r) (hrb : r ≤ b) :
    ‖D.K m r‖ ≤ (‖D.K m a‖ + D.gamma m p a * ‖D.L p b‖) * C := by
  let M := ‖D.K m a‖ + D.gamma m p a * ‖D.L p b‖
  have hga := (D.gamma_pos m p hm hp hlo hhi a ha).le
  have hM : 0 ≤ M := by dsimp [M]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM hC)
  intro x
  have hclosed : IsClosed {x : E | ‖D.K m r x‖ ≤ (M*C)*‖x‖} :=
    isClosed_le ((D.K m r).continuous.norm) (continuous_const.mul continuous_norm)
  have hsubset : (Submodule.span ℝ D.B : Set E) ⊆ {x : E | ‖D.K m r x‖ ≤ (M*C)*‖x‖} := by
    intro y hy
    obtain ⟨u, hu, v, hv, heq, hbound⟩ := hcone y hy
    have hu' := D.cone_bound m p hm hp hlo hhi a b ha hb r hr har hrb u hu
    have hv' := D.cone_bound m p hm hp hlo hhi a b ha hb r hr har hrb v hv
    change ‖D.K m r y‖ ≤ (M*C)*‖y‖
    calc
      ‖D.K m r y‖ = ‖D.K m r u - D.K m r v‖ := by rw [heq, map_sub]
      _ ≤ ‖D.K m r u‖ + ‖D.K m r v‖ := norm_sub_le _ _
      _ ≤ M * ‖u‖ + M * ‖v‖ := add_le_add hu' hv'
      _ = M * (‖u‖ + ‖v‖) := by ring
      _ ≤ M * (C * ‖y‖) := mul_le_mul_of_nonneg_left hbound hM
      _ = (M*C)*‖y‖ := by ring
  have hc := closure_minimal hsubset hclosed
  rw [hdense.closure_eq] at hc
  exact hc (Set.mem_univ x)

include hm hp hlo hhi in
theorem K_span_cont (C : ℝ) (hcone : ConeBound D.B C)
    (x : E) (hx : x ∈ (Submodule.span ℝ D.B : Set E)) :
    ContinuousOn (fun r => D.K m r x) D.J := by
  obtain ⟨u, hu, v, hv, heq, _⟩ := hcone x hx
  obtain ⟨y, hy, s, hs, rfl⟩ := hu
  obtain ⟨z, hz, t, ht, rfl⟩ := hv
  rw [heq]
  have h₁ : ContinuousOn (fun r => s * D.K m r y) D.J := continuousOn_const.mul (D.K_B_cont m p hm hp hlo hhi y hy)
  have h₂ : ContinuousOn (fun r => t * D.K m r z) D.J := continuousOn_const.mul (D.K_B_cont m p hm hp hlo hhi z hz)
  apply (h₁.sub h₂).congr
  intro r hr
  simp [map_sub, map_smul]

/-- Dense test vectors and a common operator bound extend pointwise continuity. -/
theorem continuousOn_dense (F : ℝ → E →L[ℝ] ℝ) (J : Set ℝ)
    (H : Set E) (hdense : Dense H) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ r ∈ J, ‖F r‖ ≤ M)
    (hc : ∀ y ∈ H, ContinuousOn (fun r => F r y) J)
    (x : E) : ContinuousOn (fun r => F r x) J := by
  intro r hr
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hdense.exists_dist_lt x
    (show 0 < ε/(3*(M+1)) from by positivity)
  have hdiff : ‖x-y‖ < ε/(3*(M+1)) := by simpa [dist_eq_norm, dist_comm] using hxy
  have hycont := Metric.continuousWithinAt_iff.mp (hc y hy r hr) (ε/3) (by positivity)
  obtain ⟨δ, hδ, hδ'⟩ := hycont
  refine ⟨δ, hδ, fun s hs hsr => ?_⟩
  have hsr' := hδ' hs hsr
  have hnormr : ‖F r (x-y)‖ ≤ M*‖x-y‖ :=
    ((F r).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb r hr) (norm_nonneg _))
  have hnorms : ‖F s (x-y)‖ ≤ M*‖x-y‖ :=
    ((F s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb s hs) (norm_nonneg _))
  rw [dist_eq_norm] at hsr' ⊢
  have hsmall : M * ‖x-y‖ < ε/3 := by
    have h := (lt_div_iff₀ (show 0 < 3*(M+1) by positivity)).1 hdiff
    nlinarith [norm_nonneg (x-y)]
  have heq : F s x - F r x = (F s (x-y) + (F s y - F r y)) - F r (x-y) := by
    simp [map_sub]
  rw [heq]
  calc
    ‖(F s (x-y) + (F s y - F r y)) - F r (x-y)‖
      ≤ ‖F s (x-y) + (F s y - F r y)‖ + ‖F r (x-y)‖ := norm_sub_le _ _
    _ ≤ (‖F s (x-y)‖ + ‖F s y - F r y‖) + ‖F r (x-y)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ < ε := by linarith

include hm hp hlo hhi in
theorem weak_cont (a b : ℝ) (ha : a ∈ D.J) (hb : b ∈ D.J)
    (hinterval : ∀ r ∈ D.J, a ≤ r ∧ r ≤ b)
    (C : ℝ) (hC : 0 ≤ C) (hcone : ConeBound D.B C)
    (hdense : Dense (Submodule.span ℝ D.B : Set E)) (x : E) :
    ContinuousOn (fun r => D.K m r x) D.J := by
  have hga := (D.gamma_pos m p hm hp hlo hhi a ha).le
  exact continuousOn_dense (D.K m) D.J _ hdense _ (by positivity)
    (fun r hr => D.uniform_bound m p hm hp hlo hhi a b ha hb C hC hcone hdense
      r hr (hinterval r hr).1 (hinterval r hr).2)
    (D.K_span_cont m p hm hp hlo hhi C hcone) x

end Family
end
end Steinwart

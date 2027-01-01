import RateLaw
open Set Metric MeasureTheory Filter
open scoped ENNReal symmDiff RealInnerProductSpace NNReal Topology
namespace Steiner
noncomputable section

def powerExponent (d : ℕ) (β : ℝ) : ℝ := ((3*d:ℕ):ℝ)+β
lemma powerExponent_pos {d : ℕ} (hd : 0<d) {β : ℝ} (hβ : 0≤β) :
    0<powerExponent d β := by unfold powerExponent; positivity

/-- Extend the local power lower bound of Q to the bounded range of
thresholds that can have nonzero probability. -/
lemma power_on_thresholds (Q : ℝ→ℝ) (hQ : ∀ t>0,0<Q t) (hmono : Monotone Q)
    {c E0 a s0 β : ℝ} (hc : 0<c) (h0 : 0≤E0) (ha : 0<a) (hs0 : 0<s0) (hβ : 0≤β)
    (hsmall : ∀ s,0<s→s<s0→a*s^β≤Q s) :
    ∃ b : ℝ, 0<b ∧ ∀ ε,0<ε→ε≤E0→b*ε^β≤Q (c*ε) := by
  let M := 1+E0
  have hM : 0<M := by dsimp [M]; linarith
  let b := min (a*c^β) (Q (s0/2)/M^β)
  have hp : 0<Q (s0/2) := hQ _ (by linarith)
  have hMp : 0<M^β := Real.rpow_pos_of_pos hM _
  have hbp : 0<b := lt_min (mul_pos ha (Real.rpow_pos_of_pos hc _)) (div_pos hp hMp)
  refine ⟨b,hbp,fun ε hε he0=>?_⟩
  have hεp : 0<ε^β := Real.rpow_pos_of_pos hε _
  by_cases hs : c*ε<s0
  · have hh := hsmall (c*ε) (mul_pos hc hε) hs
    rw [Real.mul_rpow hc.le hε.le,← mul_assoc] at hh
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hεp.le).trans hh
  · have heM : ε≤M := by dsimp [M]; linarith
    have hpow := Real.rpow_le_rpow hε.le heM hβ
    have hbound : b*ε^β≤Q (s0/2) := calc
      _ ≤ Q (s0/2)/M^β*ε^β := mul_le_mul_of_nonneg_right (min_le_right _ _) hεp.le
      _ ≤ Q (s0/2)/M^β*M^β := mul_le_mul_of_nonneg_left hpow (div_nonneg hp.le hMp.le)
      _ = _ := div_mul_cancel₀ _ hMp.ne'
    exact hbound.trans (hmono (by linarith))

theorem polynomial_tail {d} {R} (hR : 1≤R) {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ℕ→Ω→Sphere d) (Q : ℝ→ℝ) {c : ℝ} (hc : 0<c)
    (hQ : ∀ t>0,0<Q t) (hmono : Monotone Q) (hTail : TailBound S K0 μ U Q c)
    {a s0 β : ℝ} (ha : 0<a) (hs0 : 0<s0) (hβ : 0≤β)
    (hsmall : ∀ s,0<s→s<s0→a*s^β≤Q s) :
    ∃ b : ℝ, 0<b ∧ ∀ n : ℕ, 0<n→∀ ε : ℝ, 0<ε→
      μ.real {ω|ε≤energy S K0 U n ω}≤deficit K0.val/((n:ℝ)*b*ε^powerExponent d β) := by
  let E0 := deficit K0.val
  have h0 : 0≤E0 := deficit_nonneg K0.property
  obtain ⟨b,hb,hbq⟩ := power_on_thresholds Q hQ hmono hc h0 ha hs0 hβ hsmall
  refine ⟨c*b,mul_pos hc hb,?_⟩
  intro n hn ε hε
  by_cases he : ε≤E0
  · have hq := hbq ε hε he
    have hden : 0<(n:ℝ)*(c*b)*ε^powerExponent d β :=
      mul_pos (mul_pos (by exact_mod_cast hn) (mul_pos hc hb)) (Real.rpow_pos_of_pos hε _)
    have hle : (n:ℝ)*(c*b)*ε^powerExponent d β ≤ (n:ℝ)*c*ε^(3*d)*Q (c*ε) := by
      unfold powerExponent
      rw [Real.rpow_add hε, Real.rpow_natCast]
      calc
        _ = (n:ℝ)*c*ε^(3*d)*(b*ε^β) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
    exact (hTail n hn ε hε).trans (div_le_div_of_nonneg_left h0 hden hle)
  · have hnone : {ω|ε≤energy S K0 U n ω} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have hh := energy_antitone hR S K0 U ω (Nat.zero_le n)
      change energy S K0 U n ω≤E0 at hh
      exact he (hω.trans hh)
    rw [hnone]; simp only [measureReal_empty]
    exact div_nonneg h0 (by positivity)

end
end Steiner

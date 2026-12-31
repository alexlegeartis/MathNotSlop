import Kink
open MeasureTheory Set Finset Filter
open scoped ENNReal NNReal Topology BigOperators
namespace Kolyada
noncomputable section

/-- Kolyada's order is the least integer strictly exceeding 1 + 1/p. -/
theorem order_minimal {p : ℝ} (hp : 1 ≤ p) :
    1+1/p < (order p:ℝ) ∧ ∀ n : ℕ, n < order p → (n:ℝ) ≤ 1+1/p := by
  constructor
  · have H := beta_pos hp
    unfold beta at H
    linarith
  · intro n hn
    by_cases h : p=1
    · subst p
      simp [order] at hn
      have hh : n ≤ 2 := by omega
      norm_num
      exact_mod_cast hh
    · simp [order,h] at hn
      have hh : n ≤ 1 := by omega
      have hh' : (n:ℝ) ≤ 1 := by exact_mod_cast hh
      have h' : 0 ≤ 1/p := by positivity
      linarith

/-- The two relevant difference orders really are the binomial differences in the source. -/
theorem binomial_difference {k : ℕ} (hk : k=2 ∨ k=3) (g : ℝ → ℝ) (h x : ℝ) :
    dif k g h x = ∑ i ∈ range (k+1), (-1:ℝ)^(k-i)*(Nat.choose k i:ℝ)*g (x+(i:ℝ)*h) := by
  rcases hk with rfl|rfl <;> norm_num [dif,d2,d3,sum_range_succ,Nat.choose] <;> ring

theorem dif_zero (k : ℕ) (g : ℝ → ℝ) : dif k g 0 = fun _ => 0 := by
  funext x
  by_cases hk : k=2 <;> simp [dif,d2,d3,hk] <;> ring

/-- Supremum of the source's forward-difference Lp norms over 0≤h≤t. -/
def omega (p : ℝ) (k : ℕ) (g : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ h : ℝ, ⨆ (_ : 0 ≤ h ∧ h ≤ t), intervalNorm p (dif k g h) 0 (1-(k:ℝ)*h)

/-- The critical theta=infinity Besov space, using the modulus in the primary source. -/
def CriticalMod (p : ℝ) (g : ℝ → ℝ) : Prop :=
  Measurable g ∧ intervalNorm p g 0 1 < ∞ ∧ ∃ C : ℝ, 0 ≤ C ∧
  ∀ t : ℝ, 0 < t → t ≤ 1/(order p:ℝ) →
    omega p (order p) g t ≤ ENNReal.ofReal (C*t^(1+1/p))

theorem critical_equiv_mod {p : ℝ} (hp : 1 ≤ p) (g : ℝ → ℝ) :
    Critical p g ↔ CriticalMod p g := by
  have hp0 : 0 < p := by linarith
  constructor
  · rintro ⟨hg,hLp,C,hC,h⟩
    refine ⟨hg,hLp,C,hC,?_⟩
    intro t ht htk
    unfold omega
    apply iSup_le
    intro z
    apply iSup_le
    intro hz
    by_cases hz0 : z=0
    · subst z
      simp [dif_zero,intervalNorm,L]
    · have hpos : 0<z := lt_of_le_of_ne hz.1 (Ne.symm hz0)
      refine (h z hpos (hz.2.trans htk)).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.1 hz.2 (by positivity)) hC
  · rintro ⟨hg,hLp,C,hC,h⟩
    refine ⟨hg,hLp,C,hC,?_⟩
    intro t ht htk
    refine le_trans ?_ (h t ht htk)
    unfold omega
    exact le_iSup_of_le t (le_iSup_of_le ⟨ht.le,le_rfl⟩ le_rfl)

/-- The original printed distribution-infimum rearrangement on positive t. -/
theorem rearr_source (g : ℝ → ℝ) {t : ℝ} (ht : 0<t) :
    rearr g t = sInf {y : ℝ | 0<y ∧
      volume (Icc 0 1 ∩ {x : ℝ | y < |g x|}) < ENNReal.ofReal t} := by
  simp [rearr,dist,ht]

/-- Full result of the pinned note: a SINGLE continuous positive function for EVERY finite p≥1.
    The original boundedness question is thereby answered negatively at the endpoint. -/
theorem simultaneous_critical_Besov_counterexample :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 < g x) ∧
      ∀ p : ℝ, 1 ≤ p → CriticalMod p g ∧ ¬ CriticalMod p (rearr g) := by
  refine ⟨f,f_cont,(fun x _ => f_pos x),?_⟩
  intro p hp
  exact ⟨(critical_equiv_mod hp f).1 (f_critical hp),fun h => rearr_not_critical hp ((critical_equiv_mod hp (rearr f)).2 h)⟩

/-- Pointwise-difference formulation exactly as in the pinned note. -/
theorem simultaneous_difference_counterexample :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 < g x) ∧
      ∀ p : ℝ, 1 ≤ p → Critical p g ∧ ¬ Critical p (rearr g) :=
  ⟨f,f_cont,fun x _ => f_pos x,fun p hp => ⟨f_critical hp,rearr_not_critical hp⟩⟩

end
end Kolyada

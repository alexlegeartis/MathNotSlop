import Coordinates
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
/-- The normalized heat convolution from Bauer–Coburn–Isralowitz,
(1.1), in arbitrary positive real Cartesian dimension. -/
def StandardHeat (d : ℕ) (t : ℝ) (f : (Fin d→ℝ)→ℝ) (x : Fin d→ℝ) : ℝ :=
  ∫ y : Fin d→ℝ, (4*Real.pi*t)^(-(d:ℝ)/2) *
    Real.exp (-(∑ i,(x i-y i)^2)/(4*t))*f y
theorem heatFin_eq_standard (d : ℕ) {t : ℝ} (ht : 0 < t) (f : (Fin d→ℝ)→ℝ) :
    heatFin d t f = StandardHeat d t f := by
  funext x
  rw [heatFin_normalized]
  unfold StandardHeat
  have ha : 0 ≤ 4*Real.pi*t := by positivity
  have hnorm : ((Real.sqrt (4*Real.pi*t))⁻¹)^d = (4*Real.pi*t)^(-(d:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha, ← Real.rpow_mul_natCast ha]
    congr 1; ring
  simp only [hnorm]
def BoundedReal {E : Type} (f : E → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C
theorem data_bounded (d : ℕ) (β b : ℝ) : BoundedReal (extend d (g β b) ∘ split d) :=
  ⟨∑' k,A k,tsum_nonneg (fun k => (A_pos k).le),fun x => extend_bounded d β b (split d x)⟩
theorem data_smoothZero (leib : LeibnizBound) (d : ℕ) {β b : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) :
    SmoothZero (extend d (g β b) ∘ split d) :=
  smoothZero_split d (extend_smoothZero leib d (g_smoothZero hβ hb))
/-- Both time thresholds for the same two functions, simultaneously for
all finite real p≥1, all positive t, and every positive real dimension.
All Fréchet derivatives (including order zero) vanish at infinity. -/
theorem bci_thresholds_succ (gauss : GaussianCosIntegral) (leib : LeibnizBound)
    (d : ℕ) (β : ℝ) (hβ : 0 < β) :
    ∃ f0 f1 : (Fin (d+1)→ℝ)→ℝ,
      SmoothZero f0 ∧ SmoothZero f1 ∧ BoundedReal f0 ∧ BoundedReal f1 ∧
      ∀ (p t : ℝ), 1 ≤ p → 0 < t →
        (MemLp (StandardHeat (d+1) t f0) (ENNReal.ofReal p) volume ↔ β ≤ p*t) ∧
        (MemLp (StandardHeat (d+1) t f1) (ENNReal.ofReal p) volume ↔ β < p*t) := by
  refine ⟨extend d (g β 0) ∘ split d,extend d (g β 1) ∘ split d,
    data_smoothZero leib d hβ (by norm_num),data_smoothZero leib d hβ (by norm_num),
    data_bounded d β 0,data_bounded d β 1,fun p t hp ht => ?_⟩
  rw [← heatFin_eq_standard (d+1) ht, ← heatFin_eq_standard (d+1) ht,
    heatFin_Lp_iff gauss d β 0 (zero_lt_one.trans_le hp) ht,
    heatFin_Lp_iff gauss d β 1 (zero_lt_one.trans_le hp) ht]
  exact one_dim_thresholds gauss hβ hp ht
theorem bci_thresholds (gauss : GaussianCosIntegral) (leib : LeibnizBound)
    (d : ℕ) (hd : 0 < d) (β : ℝ) (hβ : 0 < β) :
    ∃ f0 f1 : (Fin d→ℝ)→ℝ,
      SmoothZero f0 ∧ SmoothZero f1 ∧ BoundedReal f0 ∧ BoundedReal f1 ∧
      ∀ (p t : ℝ), 1 ≤ p → 0 < t →
        (MemLp (StandardHeat d t f0) (ENNReal.ofReal p) volume ↔ β ≤ p*t) ∧
        (MemLp (StandardHeat d t f1) (ENNReal.ofReal p) volume ↔ β < p*t) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact bci_thresholds_succ gauss leib k β hβ
/-- The literal original backward-integrability implication fails already
for bounded, smooth data, in every positive real dimension and every
finite p≥1. -/
theorem bci_question2_negative (gauss : GaussianCosIntegral) (leib : LeibnizBound)
    (d : ℕ) (hd : 0 < d) (p : ℝ) (hp : 1 ≤ p) :
    ∃ f : (Fin d→ℝ)→ℝ, BoundedReal f ∧ SmoothZero f ∧
      ∃ (t₀ t : ℝ), 0 < t₀ ∧ 0 < t ∧ t<t₀ ∧
        MemLp (StandardHeat d t₀ f) (ENNReal.ofReal p) volume ∧
        ¬ MemLp (StandardHeat d t f) (ENNReal.ofReal p) volume := by
  obtain ⟨f0,f1,hs0,hs1,hb0,hb1,h⟩ := bci_thresholds gauss leib d hd 1 zero_lt_one
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have ht0 : 0 < 1/p := by positivity
  have ht : 0 < 1/(2*p) := by positivity
  refine ⟨f0,hb0,hs0,1/p,1/(2*p),ht0,ht,?_,?_,?_⟩
  · apply (div_lt_div_iff₀ (by positivity) hp0).2
    linarith
  · apply (h p (1/p) hp ht0).1.2
    field_simp
    norm_num
  · intro hm
    have hh := (h p (1/(2*p)) hp ht).1.1 hm
    have heq : p*(1/(2*p))=1/2 := by field_simp
    rw [heq] at hh
    norm_num at hh
/-- The original complex n-space uses 2n real Lebesgue coordinates. -/
theorem bci_question2_even_dimensions (gauss : GaussianCosIntegral) (leib : LeibnizBound)
    (n : ℕ) (hn : 0 < n) (p : ℝ) (hp : 1 ≤ p) :
    ∃ f : (Fin (2*n)→ℝ)→ℝ, BoundedReal f ∧ SmoothZero f ∧
      ∃ (t₀ t : ℝ), 0 < t₀ ∧ 0 < t ∧ t<t₀ ∧
        MemLp (StandardHeat (2*n) t₀ f) (ENNReal.ofReal p) volume ∧
        ¬ MemLp (StandardHeat (2*n) t f) (ENNReal.ofReal p) volume :=
  bci_question2_negative gauss leib (2*n) (by omega) p hp
end
end BCI
#print axioms BCI.heatFin_eq_standard
#print axioms BCI.bci_thresholds_succ
#print axioms BCI.bci_thresholds
#print axioms BCI.bci_question2_negative
#print axioms BCI.bci_question2_even_dimensions
#print axioms BCI.centers_dist
#print axioms BCI.interference_gauss
#print axioms BCI.U_lower
#print axioms BCI.heat_packet
#print axioms BCI.heat_sum
#print axioms BCI.U_integrable
#print axioms BCI.good_measure
#print axioms BCI.lower_norm
#print axioms BCI.U_not_integrable
#print axioms BCI.one_dim_thresholds
#print axioms BCI.gaus_deriv
#print axioms BCI.packet_deriv_decay
#print axioms BCI.g_smoothZero
#print axioms BCI.smoothZero_tensor
#print axioms BCI.gaussPi_smoothZero
#print axioms BCI.heatD_tensor
#print axioms BCI.phi_power_mass_pos
#print axioms BCI.Lp_tensor_iff
#print axioms BCI.heatFin_split

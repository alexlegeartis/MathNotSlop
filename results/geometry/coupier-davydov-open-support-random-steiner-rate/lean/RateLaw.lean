import RateBC
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Set Metric MeasureTheory Filter
open scoped ENNReal symmDiff RealInnerProductSpace NNReal Topology
namespace Steiner
noncomputable section

def epsilonJ (j : ℕ) : ℝ := (2:ℝ)⁻¹ ^ j
lemma epsilonJ_pos (j : ℕ) : 0<epsilonJ j := by unfold epsilonJ; positivity
lemma epsilonJ_antitone : Antitone epsilonJ := by
  intro i j h
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- This is exactly the displayed N_j in the note, with 2^{-j} retained as a positive reciprocal. -/
def cutoff (d : ℕ) (Q : ℝ→ℝ) (c E0 : ℝ) (j : ℕ) : ℕ :=
  ⌈(1+E0)*(j:ℝ)^2/(c*(epsilonJ j)^(3*d)*Q (c*epsilonJ j))⌉₊

lemma cutoff_formula (d : ℕ) (Q : ℝ→ℝ) (c E0 : ℝ) (j : ℕ) :
    cutoff d Q c E0 j = ⌈(1+E0)*(j:ℝ)^2*(2:ℝ)^(3*d*j)/(c*Q (c*epsilonJ j))⌉₊ := by
  unfold cutoff epsilonJ
  congr 1
  rw [← pow_mul,Nat.mul_comm j (3*d),inv_pow]
  by_cases hc : c=0
  · simp [hc]
  by_cases hQ : Q (c*((2:ℝ)^j)⁻¹)=0
  · simp [hQ]
  field_simp

lemma cutoff_pos {d : ℕ} {Q : ℝ→ℝ} {c E0 : ℝ} (hc : 0<c) (h0 : 0≤E0)
    (hQ : ∀ t>0,0<Q t) {j : ℕ} (hj : 0<j) :
    0<cutoff d Q c E0 j := by
  apply Nat.ceil_pos.mpr
  have he := epsilonJ_pos j
  have ht := hQ _ (mul_pos hc he)
  positivity

lemma cutoff_mono {d : ℕ} {Q : ℝ→ℝ} {c E0 : ℝ} (hc : 0<c) (h0 : 0≤E0)
    (hQ : ∀ t>0,0<Q t) (hmono : Monotone Q) :
    Monotone (cutoff d Q c E0) := by
  intro i j hij
  apply Nat.ceil_mono
  have hei := epsilonJ_pos i
  have hej := epsilonJ_pos j
  have hdeni : 0<c*epsilonJ i ^ (3*d)*Q (c*epsilonJ i) := mul_pos
    (mul_pos hc (pow_pos hei _)) (hQ _ (mul_pos hc hei))
  have hdenj : 0<c*epsilonJ j ^ (3*d)*Q (c*epsilonJ j) := mul_pos
    (mul_pos hc (pow_pos hej _)) (hQ _ (mul_pos hc hej))
  have hdmono : c*epsilonJ j ^ (3*d)*Q (c*epsilonJ j)≤c*epsilonJ i ^ (3*d)*Q (c*epsilonJ i) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hej.le (epsilonJ_antitone hij) _) hc.le
    · exact hmono (mul_le_mul_of_nonneg_left (epsilonJ_antitone hij) hc.le)
    · exact (hQ _ (mul_pos hc hej)).le
    · positivity
  exact div_le_div_of_nonneg_left (by positivity) hdenj hdmono |>.trans
    (div_le_div_of_nonneg_right (by gcongr) hdenj.le)

lemma tail_at_cutoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (E : ℕ→Ω→ℝ) {d : ℕ} (Q : ℝ→ℝ) {c E0 : ℝ} (hc : 0<c) (h0 : 0≤E0)
    (hQ : ∀ t>0,0<Q t)
    (tail : ∀ n : ℕ, 0<n → ∀ ε : ℝ, 0<ε →
      μ.real {ω|ε≤E n ω}≤E0/((n:ℝ)*c*ε^(3*d)*Q (c*ε)))
    (j : ℕ) (hj : 0<j) :
    μ {ω|epsilonJ j≤E (cutoff d Q c E0 j) ω} ≤ ENNReal.ofReal (1/(j:ℝ)^2) := by
  let ε := epsilonJ j
  let b := c*ε^(3*d)*Q (c*ε)
  let N := cutoff d Q c E0 j
  have he : 0<ε := epsilonJ_pos j
  have hb : 0<b := mul_pos (mul_pos hc (pow_pos he _)) (hQ _ (mul_pos hc he))
  have hN : 0<N := cutoff_pos hc h0 hQ hj
  have hNr : 0<(N:ℝ) := by exact_mod_cast hN
  have hjr : 0<(j:ℝ) := by exact_mod_cast hj
  have hn := Nat.le_ceil ((1+E0)*(j:ℝ)^2/b)
  change (1+E0)*(j:ℝ)^2/b ≤ (N:ℝ) at hn
  have hmass := (div_le_iff₀ hb).1 hn
  have hterm : E0/((N:ℝ)*b)≤1/(j:ℝ)^2 := by
    apply (div_le_div_iff₀ (mul_pos hNr hb) (pow_pos hjr _)).2
    nlinarith [sq_nonneg (j:ℝ)]
  have ht := tail N hN ε he
  have hh : μ.real {ω|ε≤E N ω}≤1/(j:ℝ)^2 :=
    (by simpa only [b,mul_assoc] using ht.trans (by simpa only [b,mul_assoc] using hterm))
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).2
  exact hh

def rootExponent (d : ℕ) : ℝ := ((2*d : ℕ):ℝ)⁻¹
def houseConst (d : ℕ) (R : ℝ) : ℝ := (cdef d R)⁻¹ ^ rootExponent d
lemma rootExponent_pos {d} (hd : 0<d) : 0<rootExponent d := by
  unfold rootExponent
  positivity
lemma houseConst_pos {d} (hd : 0<d) {R : ℝ} (hR : 1≤R) : 0<houseConst d R :=
  Real.rpow_pos_of_pos (inv_pos.mpr (cdef_pos d hR)) _

lemma house_deficit {d} (hd : 0<d) {R} (hR : 1≤R) (K : State d R) :
    dist K.val (B d) ≤ houseConst d R*(deficit K.val)^rootExponent d := by
  have h := deficit_lower hd hR K.property
  have hcp := cdef_pos d hR
  have hroot := rootExponent_pos hd
  have hh : dist K.val (B d)^(2*d) ≤ (cdef d R)⁻¹*deficit K.val := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hcp).2 (by simpa [mul_comm] using h)
  have he := Real.rpow_le_rpow (pow_nonneg dist_nonneg _) hh hroot.le
  rw [← Real.rpow_natCast_mul dist_nonneg,
    show (((2*d:ℕ):ℝ)*rootExponent d)=1 by unfold rootExponent; field_simp,
    Real.rpow_one,Real.mul_rpow (inv_nonneg.mpr hcp.le) (deficit_nonneg K.property)] at he
  exact he

theorem law_rate {d} {R} (hR : 1≤R) {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ℕ→Ω→Sphere d) (Q : ℝ→ℝ) {c : ℝ} (hc : 0<c)
    (hQ : ∀ t>0,0<Q t) (hTail : TailBound S K0 μ U Q c) :
    ∀ᵐ ω ∂μ, ∀ᶠ j : ℕ in atTop, ∀ n≥cutoff d Q c (deficit K0.val) j,
      dist (traj S K0 U n ω).val (B d) ≤ houseConst d R * (epsilonJ j)^rootExponent d := by
  have hmono : ∀ᵐ ω ∂μ, Antitone (fun n=>energy S K0 U n ω) :=
    Eventually.of_forall (energy_antitone hR S K0 U)
  have h := dyadic_rate_bc (energy S K0 U) (cutoff d Q c (deficit K0.val)) epsilonJ hmono
    (tail_at_cutoff _ Q hc (deficit_nonneg K0.property) hQ hTail)
  filter_upwards [h] with ω hw
  filter_upwards [hw] with j hj
  intro n hn
  exact (house_deficit hd hR (traj S K0 U n ω)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (energy_nonneg S K0 U n ω) (hj n hn).le (rootExponent_pos hd).le)
    (houseConst_pos hd hR).le)

end
end Steiner

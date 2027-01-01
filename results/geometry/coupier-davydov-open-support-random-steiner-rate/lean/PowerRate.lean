import PowerTail
import DyadicTime
open Set Metric MeasureTheory Filter
open scoped ENNReal symmDiff RealInnerProductSpace NNReal Topology
namespace Steiner
noncomputable section

def finalExponent (d : ℕ) (β : ℝ) : ℝ := ((2*d:ℕ):ℝ)⁻¹*(powerExponent d β)⁻¹
lemma finalExponent_pos {d : ℕ} (hd : 0<d) {β : ℝ} (hβ : 0≤β) :
    0<finalExponent d β := mul_pos (rootExponent_pos hd) (inv_pos.mpr (powerExponent_pos hd hβ))

lemma finalExponent_formula (d : ℕ) (β : ℝ) :
    finalExponent d β = 1/(2*(d:ℝ)*(3*(d:ℝ)+β)) := by
  unfold finalExponent powerExponent
  push_cast
  rw [← mul_inv,one_div,mul_assoc]

def logRatio (n : ℕ) : ℝ := Real.log ((n:ℝ)+2)^2/(n:ℝ)
lemma logRatio_nonneg (n : ℕ) : 0≤logRatio n := by unfold logRatio; positivity

theorem power_rate {d} {R} (hR : 1≤R) {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ℕ→Ω→Sphere d) (Q : ℝ→ℝ) {c : ℝ} (hc : 0<c)
    (hQ : ∀ t>0,0<Q t) (hmono : Monotone Q) (hTail : TailBound S K0 μ U Q c)
    {a s0 β : ℝ} (ha : 0<a) (hs0 : 0<s0) (hβ : 0≤β)
    (hsmall : ∀ s,0<s→s<s0→a*s^β≤Q s) :
    ∃ C : ℝ, 0<C ∧ ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      dist (traj S K0 U n ω).val (B d) ≤ C*(logRatio n)^finalExponent d β := by
  obtain ⟨b,hb,hPower⟩ := polynomial_tail hR S K0 μ U Q hc hQ hmono hTail ha hs0 hβ hsmall
  let E0 := deficit K0.val
  have h0 : 0≤E0 := deficit_nonneg K0.property
  let p := powerExponent d β
  have hp : 0<p := powerExponent_pos hd hβ
  let A := (1+E0)/b
  have hA : 0<A := div_pos (by linarith) hb
  let t (j : ℕ) := (A*(j:ℝ)^2/(2:ℝ)^j)^p⁻¹
  have htpos (j : ℕ) (hj : 0<j) : 0<t j := by
    have hjr : 0<(j:ℝ) := by exact_mod_cast hj
    exact Real.rpow_pos_of_pos (by positivity) _
  have htp (j : ℕ) : (t j)^p = A*(j:ℝ)^2/(2:ℝ)^j :=
    Real.rpow_inv_rpow (by positivity) hp.ne'
  have htail (j : ℕ) (hj : 0<j) :
      μ {ω|t j≤energy S K0 U (2^j) ω}≤ENNReal.ofReal (1/(j:ℝ)^2) := by
    have hjr : 0<(j:ℝ) := by exact_mod_cast hj
    have ht' := hPower (2^j) (by positivity) (t j) (htpos j hj)
    change μ.real {ω|t j≤energy S K0 U (2^j) ω}≤E0/(((2^j:ℕ):ℝ)*b*(t j)^p) at ht'
    rw [htp,Nat.cast_pow,Nat.cast_ofNat] at ht'
    have hden : (2:ℝ)^j*b*(A*(j:ℝ)^2/(2:ℝ)^j)=(1+E0)*(j:ℝ)^2 := by
      dsimp [A]; field_simp
    rw [hden] at ht'
    have hlim : E0/((1+E0)*(j:ℝ)^2)≤1/(j:ℝ)^2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [sq_nonneg (j:ℝ)]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).2 (ht'.trans hlim)
  have hevent := dyadic_rate_bc (energy S K0 U) (fun j=>2^j) t
    (Eventually.of_forall (energy_antitone hR S K0 U)) htail
  let D := 2*A/Real.log 2^2
  have hD : 0<D := div_pos (by positivity) (pow_pos (Real.log_pos (by norm_num)) _)
  let r := finalExponent d β
  have hr : 0<r := finalExponent_pos hd hβ
  refine ⟨houseConst d R*D^r,mul_pos (houseConst_pos hd hR) (Real.rpow_pos_of_pos hD _),?_⟩
  filter_upwards [hevent] with ω hw
  let F (n : ℕ) := (energy S K0 U n ω)^p
  have hF : Antitone F := by
    intro i j hij
    exact Real.rpow_le_rpow (energy_nonneg S K0 U j ω)
      (energy_antitone hR S K0 U ω hij) hp.le
  have hdy : ∀ᶠ j : ℕ in atTop, F (2^j)≤A*(j:ℝ)^2/(2:ℝ)^j := by
    filter_upwards [hw] with j hj
    have he := hj (2^j) le_rfl
    have hh := Real.rpow_le_rpow (energy_nonneg S K0 U (2^j) ω) he.le hp.le
    rw [htp] at hh
    exact hh
  have hfin := dyadic_time_rate F hF hA.le hdy
  filter_upwards [hfin] with n hn
  have hn' : F n≤D*logRatio n := by simpa [logRatio,D,mul_div_assoc] using hn
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (energy_nonneg S K0 U n ω) _) hn' hr.le
  have hpr : p*r=rootExponent d := by
    change p*(rootExponent d*p⁻¹)=rootExponent d
    rw [show p*(rootExponent d*p⁻¹)=rootExponent d*(p*p⁻¹) by ring,mul_inv_cancel₀ hp.ne',mul_one]
  have henergy : (energy S K0 U n ω)^rootExponent d ≤ D^r*(logRatio n)^r := by
    change ((energy S K0 U n ω)^p)^r ≤ (D*logRatio n)^r at hrpow
    rw [← Real.rpow_mul (energy_nonneg S K0 U n ω),hpr,Real.mul_rpow hD.le (logRatio_nonneg n)] at hrpow
    exact hrpow
  calc
    _ ≤ houseConst d R*(energy S K0 U n ω)^rootExponent d := house_deficit hd hR _
    _ ≤ houseConst d R*(D^r*(logRatio n)^r) := mul_le_mul_of_nonneg_left henergy (houseConst_pos hd hR).le
    _ = _ := by ring

end
end Steiner

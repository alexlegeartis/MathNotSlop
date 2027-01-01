import Bounds
import Transform

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
variable {n : ℕ}
def axis (i : Fin n) : V n := fun j => if j=i then 1 else 0
lemma radius_axis (i : Fin n) : radius (axis i) = 1 := by
  unfold radius axis; simp [ite_pow]
lemma absdet_orthogonal {U : Matrix (Fin n) (Fin n) ℝ} (h : Uᵀ * U = 1) : |U.det| = 1 := by
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h2
  rcases mul_self_eq_one_iff.mp h2 with h | h <;> simp [h]

-- "Cross" includes the mass of each unoriented axis; without the evenization the two signs
-- may have unequal masses. The volume theorem applies to the evenization of this measure.
def CrossAxes (μ : Measure (V n)) : Prop := ∃ U : Matrix (Fin n) (Fin n) ℝ, Uᵀ * U = 1 ∧
  (∀ᵐ u ∂μ, ∃ i : Fin n, u = U *ᵥ axis i ∨ u = -(U *ᵥ axis i)) ∧
  ∀ i : Fin n, μ.real {u | u = U *ᵥ axis i ∨ u = -(U *ᵥ axis i)} = 1

-- Lutwak--Yang--Zhang, Volume inequalities for subspaces of L_p,
-- Theorem 1 and (0.1),(0.3), pp.4--5 of author PDF. This is Ball's inequality
-- for general isotropic measures and its known equality clause; evenize when necessary.
def BallVolume (n : ℕ) : Prop := ∀ (μ : Measure (V n)) [IsFiniteMeasure μ],
    UnitMeasure μ → Isotropic μ → ∀ p : ℝ, 1 ≤ p →
    KV μ p ≤ volp n p ∧ (p ≠ 2 → (KV μ p = volp n p ↔ CrossAxes μ))
-- The standard ell_p ball volume formula, Ball (arXiv:math/9201205v1),
-- Proposition 8 and sentence after Lemma 9 (pp.10--11), also LYZ Eq.(0.1) conventions.
def BallFormula (n : ℕ) : Prop := ∀ p : ℝ, 1 ≤ p →
    (volume {x : V n | (∑ i, |x i| ^ p) ≤ 1}).toReal = volp n p

lemma det_basis_binary (k : Fin n → Fin n) :
    detAbs (fun j => axis (k j)) = 0 ∨ detAbs (fun j => axis (k j)) = 1 := by
  by_cases hk : Function.Injective k
  · let σ := Equiv.ofBijective k ⟨hk, Finite.injective_iff_surjective.mp hk⟩
    have he : cols (fun j => axis (k j)) = (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id σ := by
      ext i j
      change (if i=k j then (1:ℝ) else 0) = _
      rw [Matrix.submatrix_apply, Matrix.one_apply]
      rfl
    right; unfold detAbs; rw [he, Matrix.det_permute', Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · unfold Function.Injective at hk
    push_neg at hk
    obtain ⟨i,j,hij,hne⟩ := hk
    have he : (cols (fun j => axis (k j))).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun l => by simp [cols, hij])
    left; simp [detAbs, he]
lemma det_cross_tuple (U : Matrix (Fin n) (Fin n) ℝ) (h : Uᵀ * U = 1)
    (v : Fin n → V n) (hv : ∀ j, ∃ i : Fin n, v j = U *ᵥ axis i ∨ v j = -(U *ᵥ axis i)) :
    detAbs v = 0 ∨ detAbs v = 1 := by
  have hs : ∀ j, ∃ (i : Fin n) (r : ℝ), |r| = 1 ∧ v j = r • (U *ᵥ axis i) := by
    intro j; obtain ⟨i,hi|hi⟩ := hv j
    · exact ⟨i,1,by simp,by simpa using hi⟩
    · exact ⟨i,-1,by simp,by simpa using hi⟩
  choose k r hr hv' using hs
  have he : v = fun j => r j • (U *ᵥ axis (k j)) := funext hv'
  rw [he, detAbs_scale, detAbs_trans U, absdet_orthogonal h]
  simp [hr,det_basis_binary]

lemma D_cross (μ : Measure (V n)) [IsFiniteMeasure μ] (hu : UnitMeasure μ) (hi : Isotropic μ)
    (hc : CrossAxes μ) {p : ℝ} (hp : 0 < p) : D μ p = n.factorial := by
  obtain ⟨U,hU,haxes,_hmass⟩ := hc
  rw [← second_moment hu hi]
  unfold D
  apply integral_congr_ae
  have haa : ∀ᵐ v : Fin n → V n ∂Measure.pi (fun _ => μ), ∀ j, ∃ i : Fin n,
      v j = U *ᵥ axis i ∨ v j = -(U *ᵥ axis i) :=
    ae_all_iff.mpr (fun j => (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => μ) (i:=j)) haxes)
  filter_upwards [haa] with v hv
  rcases det_cross_tuple U hU v hv with h|h <;> simp [h, Real.zero_rpow hp.ne']

lemma KV_iso_two (ballFormula : BallFormula n) (μ : Measure (V n)) [IsFiniteMeasure μ]
    (hu : UnitMeasure μ) (hi : Isotropic μ) : KV μ 2 = volp n 2 := by
  unfold KV K
  simp_rw [iso_Q2 hu hi, radius_sq]
  simpa only [Real.rpow_two, sq_abs] using ballFormula 2 (by norm_num)

-- Common invariant product bound for p>1 (also gives a nonsharp p=1 bound).
def factor (n : ℕ) (p : ℝ) : ℝ :=
  if 2 ≤ p then (n.factorial:ℝ)^(1/p) else Real.sqrt n.factorial * (n:ℝ)^((n:ℝ)*(1/p-1/2))
lemma factor_pos (hn : 0 < n) {p : ℝ} (hp : 0 < p) : 0 < factor n p := by
  unfold factor; split <;> positivity [Nat.factorial_pos n]
lemma normalized_bound (had : HadamardBound n) (ball : BallVolume n)
    (μ : Measure (V n)) [IsFiniteMeasure μ] (hu : UnitMeasure μ) (hi : Isotropic μ)
    (p : ℝ) (hp : 1 ≤ p) : KV μ p * D μ p ^ (1/p) ≤ volp n p * factor n p := by
  have hv := (ball μ hu hi p hp).1
  have hd : D μ p ^ (1/p) ≤ factor n p := by
    unfold factor; split
    · next hp2 => exact Real.rpow_le_rpow (D_nonneg μ p) (D_large had hu hi hp2) (by positivity)
    · next hp2 => exact D_small had hu hi (by linarith) (lt_of_not_ge hp2)
  exact mul_le_mul hv hd (Real.rpow_nonneg (D_nonneg μ p) _) (volp_pos n (by linarith : 0 < p)).le

lemma normalized_eq_iff (had : HadamardBound n) (ball : BallVolume n)
    (μ : Measure (V n)) [IsFiniteMeasure μ] (hu : UnitMeasure μ) (hi : Isotropic μ)
    {p : ℝ} (hp : 2 < p) :
    KV μ p * D μ p ^ (1/p) = volp n p * (n.factorial:ℝ)^(1/p) ↔ CrossAxes μ := by
  have hv := ball μ hu hi p (by linarith : 1 ≤ p)
  have hd : D μ p ^ (1/p) ≤ (n.factorial:ℝ)^(1/p) :=
    Real.rpow_le_rpow (D_nonneg μ p) (D_large had hu hi hp.le) (by positivity)
  have hpos : 0 < (n.factorial:ℝ)^(1/p) := by positivity [Nat.factorial_pos n]
  constructor
  · intro h
    apply (hv.2 hp.ne').mp
    apply le_antisymm hv.1
    by_contra! hlt
    have hh := mul_lt_mul_of_pos_right hlt hpos
    have hbound := mul_le_mul_of_nonneg_left hd (KV_nonneg μ p)
    linarith
  · intro h
    rw [(hv.2 hp.ne').mpr h, D_cross μ hu hi h (by linarith)]

-- The actual, unnormalized surface measure on the Euclidean unit sphere, viewed on V n.
def sigma (n : ℕ) : Measure (V n) := (n : ℝ≥0∞) •
  Measure.map direction (volume.restrict {x : V n | radius x < 1})
def SI (g : V n → V n) (p : ℝ) : ℝ := ∫ x, (GQ volume g p x) ^ (-(n:ℝ)/p) ∂sigma n
-- Polar coordinates for a norm unit ball (Ball, Lemma 7 proof, PDF p10), applied to
-- the L^p norm x↦GQ(g,p,x)^(1/p). Includes positivity/finiteness of its ball volume.
def PolarFormula (n : ℕ) : Prop := ∀ (g : V n → V n) (p : ℝ), 1 ≤ p → Measurable g →
    Integrable (weight g p) volume → (∀ x ≠ 0, 0 < GQ volume g p x) →
    0 < GKV volume g p ∧ SI g p = (n:ℝ) * GKV volume g p

def constantP (n : ℕ) (p : ℝ) : ℝ := ((n:ℝ) * volp n p * factor n p) ^ (-(1/(n:ℝ)))
def endpointC (n : ℕ) : ℝ := ((n:ℝ) * (kappa n)^2 * n.factorial / 2^n) ^ (-(1/(n:ℝ)))
def coefficient (n : ℕ) (p : ℝ) : ℝ := if p=1 then endpointC n else constantP n p
lemma constantP_pos (hn : 0 < n) {p : ℝ} (hp : 0 < p) : 0 < constantP n p := by
  unfold constantP; exact Real.rpow_pos_of_pos (by positivity [volp_pos n hp, factor_pos hn hp]) _
lemma endpointC_pos (hn : 0 < n) : 0 < endpointC n := by
  unfold endpointC kappa; exact Real.rpow_pos_of_pos (by positivity [volp_pos n (by norm_num : (0:ℝ)<2), Nat.factorial_pos n]) _

lemma algebra (n : ℕ) (hn : 0 < n) {p V D B : ℝ} (hp : 0 < p) (hV : 0 < V) (hD : 0 ≤ D)
    (hB : 0 < B) (h : V * D^(1/p) ≤ B) :
    ((n:ℝ)*V)^(-(1/(n:ℝ))) ≥ ((n:ℝ)*B)^(-(1/(n:ℝ))) * D^(1/((n:ℝ)*p)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let r : ℝ := 1/(n:ℝ)
  have hr : 0 < r := by positivity
  have h' : (n:ℝ)*V*D^(1/p) ≤ (n:ℝ)*B := by nlinarith [mul_le_mul_of_nonneg_left h hn'.le]
  have h'' := Real.rpow_le_rpow (by positivity : 0 ≤ (n:ℝ)*V*D^(1/p)) h' hr.le
  rw [Real.mul_rpow (by positivity : 0 ≤ (n:ℝ)*V) (Real.rpow_nonneg hD _), ← Real.rpow_mul hD] at h''
  have hpow : 1/p*r = 1/((n:ℝ)*p) := by
    dsimp [r]
    field_simp <;> ring
  rw [hpow] at h''
  change ((n:ℝ)*V)^(-r) ≥ ((n:ℝ)*B)^(-r) * D^(1/((n:ℝ)*p))
  rw [Real.rpow_neg (by positivity : 0 ≤ (n:ℝ)*V), Real.rpow_neg (by positivity : 0 ≤ (n:ℝ)*B)]
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity : 0 < (n:ℝ)*B) _)).2
  apply (le_inv_mul_iff₀ (Real.rpow_pos_of_pos (by positivity : 0 < (n:ℝ)*V) _)).2
  simpa [mul_comm] using h''
end Haddad

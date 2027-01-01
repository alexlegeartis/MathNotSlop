import Equality
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
variable {n : ℕ}
-- For the prior p=1 sharpness, a concrete smooth nonzero radial bump.
def radialBump (x : V n) : ℝ := Real.smoothTransition (1 - ∑ i, (x i)^2)
def cgrad (f : V n → ℝ) (x : V n) : V n := fun i => fderiv ℝ f x (axis i)
def Radial (f : V n → ℝ) : Prop := ∀ x y, radius x = radius y → f x=f y
lemma bump_smooth : ContDiff ℝ (⊤ : ℕ∞) (radialBump : V n → ℝ) := by
  change ContDiff ℝ (⊤ : ℕ∞) (Real.smoothTransition ∘ fun x : V n => 1 - ∑ i, (x i)^2)
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : V n => 1 - ∑ i, (x i)^2) := by fun_prop
  exact (Real.smoothTransition.contDiff (n:=⊤)).comp h
lemma bump_radial : Radial (radialBump : V n → ℝ) := by
  intro x y h; unfold radialBump; rw [← radius_sq, ← radius_sq, h]
lemma bump_compact : HasCompactSupport (radialBump : V n → ℝ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:V n) 1) ?_
  intro x hx
  change radialBump x ≠ 0 at hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)]
  intro i
  have hw : 0 < 1-∑ i, (x i)^2 := by
    by_contra! h; exact hx (Real.smoothTransition.zero_of_nonpos h)
  have hi := Finset.single_le_sum (f:=fun i => (x i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (x i), abs_nonneg (x i)]
lemma bump_nonzero : NZ (radialBump : V n → ℝ) := by
  intro h
  have he := (Continuous.ae_eq_iff_eq (μ:=volume) bump_smooth.continuous continuous_const).mp h
  have h0 := congrFun he 0
  simp [radialBump,Real.smoothTransition.one] at h0

-- Classical integration by parts: smooth compact f and its classical derivatives
-- are in every finite W^{1,p}. Kinnunen Ch.1 weak-derivative definition and Remark 1.24(1).
def SmoothWeak (n : ℕ) : Prop := ∀ (f : V n → ℝ) (p : ℝ), 1≤p → ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → Sobolev p f (cgrad f)
-- Classical p=1 zonoid volume identity in the radial case. Schneider 2014,
-- (10.69),(5.82),(10.28); Haddad 2019, Eq.(28) and its immediately preceding proof.
-- For radial smooth f the support of the zonoid has Q=c|x| by rotations; its polar is
-- the radius 1/c ball. |Z|=2^n GD/n!, hence the stated product, independently of p>1.
def RadialZonoidProduct (n : ℕ) : Prop := ∀ f : V n → ℝ,
  ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → Radial f → NZ f →
  Sobolev 1 f (cgrad f) →
  GKV volume (cgrad f) 1 * GD volume (cgrad f) 1 = (kappa n)^2 * n.factorial / 2^n

lemma radial_endpoint_sharp (sw : SmoothWeak n) (rz : RadialZonoidProduct n)
    (polar : PolarFormula n) (acl : NoFlatDirections n) (hn : 2≤n) :
    ∃ (f : V n → ℝ) (g : V n → V n), Sobolev 1 f g ∧ NZ f ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      (∀ c > coefficient n 1, SI g 1 ^ (-(1/(n:ℝ))) < c * GD volume g 1 ^ (1/((n:ℝ)*1))) := by
  have hn0 : 0<n := by omega
  let f : V n → ℝ := radialBump
  let g := cgrad f
  have hS : ContDiff ℝ (⊤ : ℕ∞) f := bump_smooth
  have hC : HasCompactSupport f := bump_compact
  have hNZ : NZ f := bump_nonzero
  have hW : Sobolev 1 f g := sw f 1 (by norm_num) hS hC
  have hP := rz f hS hC bump_radial hNZ hW
  have hspan := gradient_spans acl (by norm_num : (1:ℝ)≤1) hW hNZ
  have ⟨hkv,hsi⟩ := polar g 1 (by norm_num) hW.gm hW.gi hspan
  let B : ℝ := (kappa n)^2 * n.factorial / 2^n
  have hB : 0 < B := by unfold B kappa; positivity [volp_pos n (by norm_num : (0:ℝ)<2), Nat.factorial_pos n]
  have hp : GKV volume g 1 * GD volume g 1 ^ (1/1:ℝ) = B := by simpa [B, g] using hP
  have heq := algebra_eq n hn0 (by norm_num : (0:ℝ)<1) hkv (GD_nonneg volume g 1) hB hp
  have he : SI g 1 ^ (-(1/(n:ℝ))) = coefficient n 1 * GD volume g 1 ^ (1/((n:ℝ)*1)) := by
    rw [hsi, coefficient, if_pos rfl, endpointC]
    have he' : (n:ℝ)*B = (n:ℝ)*(kappa n)^2*n.factorial/2^n := by dsimp [B]; ring
    simpa [he'] using heq
  have hDpos : 0 < GD volume g 1 := by
    by_contra! hh
    have hz := le_antisymm hh (GD_nonneg volume g 1)
    change GKV volume g 1 * GD volume g 1 = B at hP
    rw [hz,mul_zero] at hP; linarith
  refine ⟨f,g,hW,hNZ,hS,hC,?_⟩
  intro c hc; rw [he]
  exact mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos hDpos _)
end Haddad

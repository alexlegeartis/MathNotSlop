import Comparison

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
variable {n : ℕ}

def gradCLM (v : V n) : V n →L[ℝ] ℝ := ∑ i, v i • ContinuousLinearMap.proj i
lemma gradCLM_apply (v x : V n) : gradCLM v x = dotProduct v x := by
  simp [gradCLM, dotProduct, ContinuousLinearMap.sum_apply]

-- Weak gradient in the distributional sense; real-valued measurable representatives of W^{1,p}.
structure Sobolev (p : ℝ) (f : V n → ℝ) (g : V n → V n) : Prop where
  fm : Measurable f
  gm : Measurable g
  fi : Integrable (fun x => |f x|^p) volume
  gi : Integrable (weight g p) volume
  weak : ∀ φ : V n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ i : Fin n,
    (∫ x, f x * fderiv ℝ φ x (axis i)) = -(∫ x, g x i * φ x)

def NZ (f : V n → ℝ) : Prop := ¬ (f =ᵐ[volume] fun _ => 0)

-- Consequence of the ACL characterization (Nikodym; Kinnunen Sobolev Spaces,
-- Thm 2.36 & Rem 2.37, printed p55), after an orthogonal change of axes.
-- A function constant on a.e. entire line and in finite L^p is zero along a.e. line.
def NoFlatDirections (n : ℕ) : Prop := ∀ p : ℝ, 1 ≤ p → ∀ (f : V n → ℝ) (g : V n → V n),
    Sobolev p f g → ∀ a : V n, a ≠ 0 →
      (∀ᵐ x ∂volume, dotProduct a (g x) = 0) → (f =ᵐ[volume] fun _ => 0)

lemma dot_bound (a u : V n) : |dotProduct a u| ≤ (∑ i, |a i|) * radius u := by
  unfold dotProduct
  calc
    _ ≤ ∑ i, |a i * u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |a i| * radius u := Finset.sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (radius_coord u i) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

lemma GQ_integrable (g : V n → V n) (p : ℝ) (hg : Measurable g) (hp : 0 ≤ p)
    (hw : Integrable (weight g p) volume) (a : V n) :
    Integrable (fun u => |dotProduct a (g u)| ^ p) volume := by
  refine (hw.const_mul ((∑ i, |a i|)^p)).mono'
    ((((Real.continuous_rpow_const hp).comp (continuous_dot a).abs).measurable.comp hg).aestronglyMeasurable) ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact (Real.rpow_le_rpow (abs_nonneg _) (dot_bound a (g u)) hp).trans_eq
    (Real.mul_rpow (by positivity) (radius_nonneg _))
lemma GQ_nonneg (g : V n → V n) (p : ℝ) (a : V n) : 0 ≤ GQ volume g p a :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
lemma gradient_spans (acl : NoFlatDirections n) {p : ℝ} (hp : 1 ≤ p) {f : V n → ℝ} {g : V n → V n}
    (hf : Sobolev p f g) (hnz : NZ f) (a : V n) (ha : a ≠ 0) : 0 < GQ volume g p a := by
  have hnn := GQ_nonneg g p a
  by_contra! h
  have hz : GQ volume g p a = 0 := le_antisymm h hnn
  unfold GQ at hz
  have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (GQ_integrable g p hf.gm (by linarith) hf.gi a)).mp hz
  apply hnz (acl p hp f g hf a ha ?_)
  filter_upwards [hzero] with x hx
  change |dotProduct a (g x)| ^ p = 0 at hx
  exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) (by linarith : p ≠ 0)).mp hx)

-- Original established endpoint (Haddad 2019 v1, Eq. (28), PDF p18) with its factors retained.
def Haddad28 (n : ℕ) : Prop := ∀ (f : V n → ℝ) (g : V n → V n),
  Sobolev 1 f g → NZ f →
  ((1/(n:ℝ)) * (∫ x, ((1/2:ℝ)*GQ volume g 1 x)^(-(n:ℝ)) ∂sigma n))^(-(1/(n:ℝ))) ≥
  ((1/((kappa n)^2 * n.factorial)) * GD volume g 1)^(1/(n:ℝ))

-- First prove the invariant product estimate directly for each actual gradient.
lemma gradient_product_bound (had : HadamardBound n) (ball : BallVolume n) (lew : LewisChange n)
    (g : V n → V n) (p : ℝ) (hp : 1 ≤ p) (hgm : Measurable g)
    (hgi : Integrable (weight g p) volume) (hspan : ∀ a ≠ 0, 0 < GQ volume g p a) :
    GKV volume g p * GD volume g p ^ (1/p) ≤ volp n p * factor n p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨A,hA,hiso⟩ := lew g p hp0 hgm hgi hspan
  let ν := rep volume (AG A g) p
  have hw := weight_AG_integrable volume hgm hp0.le hgi A
  haveI : IsFiniteMeasure ν := rep_finite volume _ _ hw
  have hu : UnitMeasure ν := rep_unit volume _ _ (AG_measurable A hgm) hp0
  have hi : Isotropic ν := isotropic_rep volume _ _ (AG_measurable A hgm) hp0.le hiso
  have hb := normalized_bound had ball ν hu hi p hp
  rw [show KV ν p = GKV volume (AG A g) p from rep_KV volume _ _ (AG_measurable A hgm) hp0.le,
      show D ν p = GD volume (AG A g) p from rep_D volume _ _ (AG_measurable A hgm) hp0.le hw,
      invariance volume g hp0 A hA] at hb
  exact hb

lemma gradient_p_gt_one (had : HadamardBound n) (ball : BallVolume n) (lew : LewisChange n)
    (polar : PolarFormula n) (acl : NoFlatDirections n) (hn : 0 < n)
    {p : ℝ} (hp : 1 < p) {f : V n → ℝ} {g : V n → V n}
    (hf : Sobolev p f g) (hnz : NZ f) :
    SI g p ^ (-(1/(n:ℝ))) ≥ constantP n p * GD volume g p ^ (1/((n:ℝ)*p)) := by
  have hs := gradient_spans acl hp.le hf hnz
  have h := gradient_product_bound had ball lew g p hp.le hf.gm hf.gi hs
  have ⟨hkv,hsi⟩ := polar g p hp.le hf.gm hf.gi hs
  rw [hsi]
  unfold constantP
  rw [mul_assoc (n:ℝ) (volp n p) (factor n p)]
  exact algebra n hn (by linarith) hkv (GD_nonneg _ _ _)
    (mul_pos (volp_pos n (by linarith)) (factor_pos hn (by linarith))) h

end Haddad

import Convolution
import Interpolation
import Stationarity
namespace Larch
noncomputable section
open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter Topology
/-- Uniform-in-h, exactly the source proposed cumulant estimate, in eventual finite
inequality form. The source supremum is bounded iff each h satisfies the same bound. -/
def conjectured (μ : Measure Ω) (R : ℤ→Ω→ℝ) (d : ℝ) : Prop :=
  ∃ A : ℝ,∃ N0 : ℕ,∀ N : ℕ,N0≤N→∀ h : ℤ,
    fullSum (sourceC μ R h) N≤A*(N:ℝ)^(2*d)

lemma smallness_gaussian (d c : ℝ) (hs : (∑' j,powerWeights d c j^2)<1/100) :
    7*Real.sqrt 3*(∑' j,powerWeights d c j^2)<1 := by
  let B := ∑' j,powerWeights d c j^2
  have H0 : 0≤B := tsum_nonneg fun _=>sq_nonneg _
  have Hs := Real.sqrt_le_sqrt (by norm_num : (3:ℝ)≤4)
  have H4 : Real.sqrt (4:ℝ)=2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [H4] at Hs
  change 7*Real.sqrt 3*B<1
  have H : 7*Real.sqrt 3*B≤14*B := by
    exact mul_le_mul_of_nonneg_right (by linarith) H0
  linarith

/-- The full model and explicit lower-bound certificate. In particular the fourth moment of
centered squares, actual stationarity/causality, covariance and functional convergence are
part of the mathematical witness, not informal background. -/
structure Counterexample (d c : ℝ) where
  μ : Measure Ω
  R : ℤ→Ω→ℝ
  σ : ℤ→Ω→ℝ
  gaussian : GaussianLaw μ
  model : LarchModel μ (powerWeights d c) R σ
  weightSummable : Summable (fun j=>powerWeights d c j^2)
  eighthReturn : ∀ t,MemLp (R t) 8 μ
  fourthSquare : ∀ t,MemLp (Y μ R t) 4 μ
  stationaryY : stationary μ (Y μ R)
  covariance : CovAsymptotic μ R d
  functional : FunctionalLimit μ R d
  lowerTwoTails : ∀ h r s : ℕ,0<h→
    4*powerWeights d c (h-1)^2*convolution (powerWeights d c) r*convolution (powerWeights d c) s
      ≤sourceC μ R h r s
  lowerConstPositive : 0<lowerConst d c
  distinctTimesGrowth : ∀ N : ℕ,8≤N→lowerConst d c*(N:ℝ)^(4*d)≤strictSum (sourceC μ R 1) N
  fullGrowth : ∀ N : ℕ,8≤N→lowerConst d c*(N:ℝ)^(4*d)≤fullSum (sourceC μ R 1) N
  conjectureFalse : ¬conjectured μ R d

/-- Full pinned theorem for every permitted d and every c>0 satisfying its stated
smallness condition. External premises are exactly the cited classical generic/ prior
theorems, never the selected pairing or the large cumulant sum. -/
theorem full_counterexample
    (productLaw : GaussianProductExists) (grs : GRSExistence) (gklt : GKLTLimit)
    (nelson : NelsonTen) (wick : WickPolynomialLaw)
    {d c : ℝ} (hd0 : 0<d) (hd1 : d<1/2) (hc : 0<c)
    (hsmall : (∑' j,powerWeights d c j^2)<1/100) :
    Nonempty (Counterexample d c) := by
  obtain ⟨μ,hμ⟩ := productLaw
  letI : IsProbabilityMeasure μ := hμ.probability
  let b := powerWeights d c
  have hb : ∀ j,0≤b j := fun j=>(powerWeights_pos hc j).le
  have hs : Summable (fun j=>b j^2) := powerWeights_sq_summable hd1
  obtain ⟨R,σ,model⟩ := grs μ hμ b hs (by linarith)
  have h8 : ∀ t,MemLp (R t) 8 μ ∧ (∀ n,MemLp (returnTrunc b n t) 8 μ) ∧
        convergesLp μ 8 (fun n=>returnTrunc b n t) (R t) :=
    returnTrunc_L8 nelson lp_upgrade hμ b hs hsmall model
  have h4 (t : ℤ) : MemLp (Y μ R t) 4 μ := by
    have H := (square_continuity μ hμ.probability (fun n=>returnTrunc b n t) (R t)
      (h8 t).2.1 (h8 t).1 (h8 t).2.2).2.1
    unfold Y center
    exact H.sub (memLp_const (∫ x,(R t x)^2 ∂μ))
  obtain ⟨hcov,hfunc⟩ := gklt μ hμ d c hd0 hd1 hc (smallness_gaussian d c hsmall) R σ model
  have Hfinite (M r s : ℕ) (_hr : 1<r) (_hs : 1<s) :
      4*(powerWeights d c 0)^2*lagSum (powerWeights d c) M r*lagSum (powerWeights d c) M s≤sourceC μ R 1 r s :=
    finite_lower_actual wick cumulant_continuity square_continuity hμ b hb R h8 M 1 r s (by norm_num)
  have Hdistinct := growth_lower (sourceC μ R 1) hd1 hc Hfinite
  have Hfalse := not_growth_small (sourceC μ R 1) hd0 hd1 hc Hfinite
  refine ⟨{
    μ:=μ,R:=R,σ:=σ,gaussian:=hμ,model:=model,weightSummable:=hs,
    eighthReturn:=fun t=>(h8 t).1,fourthSquare:=h4,stationaryY:=stationary_centered_squares model.measurableR model.stationaryR,covariance:=hcov,functional:=hfunc,
    lowerTwoTails:=fun h r s hh=>convolution_lower_actual wick cumulant_continuity square_continuity hμ b hb hs R h8 h r s hh,
    lowerConstPositive:=lowerConst_pos hc,distinctTimesGrowth:=Hdistinct,
    fullGrowth:=fun N hN=>(Hdistinct N hN).trans (strictSum_le_full _ _),
    conjectureFalse:=?_}⟩
  rintro ⟨A,N0,hA⟩
  exact Hfalse ⟨A,N0,fun N hN=>hA N hN 1⟩

/-- Existence even with arbitrarily small positive c, for every memory parameter in the
original range. -/
theorem full_counterexample_arbitrarily_small
    (productLaw : GaussianProductExists) (grs : GRSExistence) (gklt : GKLTLimit)
    (nelson : NelsonTen) (wick : WickPolynomialLaw)
    {d η : ℝ} (hd0 : 0<d) (hd1 : d<1/2) (hη : 0<η) :
    ∃ c : ℝ,0<c∧c<η∧(∑' j,powerWeights d c j^2)<1/100∧Nonempty (Counterexample d c) := by
  obtain ⟨c,hc,hcη,hs⟩ := arbitrarily_small_coeff hd1 hη
  exact ⟨c,hc,hcη,hs,full_counterexample productLaw grs gklt nelson wick hd0 hd1 hc hs⟩
end
end Larch
#print axioms Larch.full_counterexample
#print axioms Larch.full_counterexample_arbitrarily_small

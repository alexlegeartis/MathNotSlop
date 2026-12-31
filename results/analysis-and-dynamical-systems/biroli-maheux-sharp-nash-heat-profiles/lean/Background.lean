import Attainable
import SlowProduct
open Real Filter Set MeasureTheory Finset
open scoped Topology BigOperators ENNReal
noncomputable section
namespace BM
theorem geometric_weight_summable : Summable (fun i : ℕ => Real.exp (-index i)) := by
  have hp : 0≤Real.exp (-1:ℝ) := Real.exp_nonneg _
  have hl : Real.exp (-1:ℝ)<1 := Real.exp_lt_one_iff.2 (by norm_num)
  have he : (fun i : ℕ => Real.exp (-index i))=(fun i : ℕ => Real.exp (-1:ℝ)*(Real.exp (-1:ℝ))^i) := by
    funext i
    unfold index
    rw [←Real.exp_nat_mul,←Real.exp_add]
    congr 1; ring
  rw [he]
  exact (summable_geometric_of_lt_one hp hl).mul_left _
theorem geometric_weight_sum : (∑' i : ℕ, Real.exp (-index i))=Z := by
  have hp : 0≤Real.exp (-1:ℝ) := Real.exp_nonneg _
  have hl : Real.exp (-1:ℝ)<1 := Real.exp_lt_one_iff.2 (by norm_num)
  have he : (fun i : ℕ => Real.exp (-index i))=(fun i : ℕ => Real.exp (-1:ℝ)*(Real.exp (-1:ℝ))^i) := by
    funext i
    unfold index
    rw [←Real.exp_nat_mul,←Real.exp_add]
    congr 1; ring
  rw [he,tsum_mul_left,tsum_geometric_of_lt_one hp hl,Real.exp_neg]
  unfold Z
  have h : Real.exp 1≠0 := Real.exp_ne_zero _
  have he' : Real.exp 1-1≠0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.2 (by norm_num)))
  field_simp [h,he']
theorem atomic_weight_sum : (∑' i,mu i)=1 := by
  unfold mu
  simp_rw [div_eq_mul_inv]
  rw [tsum_mul_right,geometric_weight_sum,mul_inv_cancel₀ Z_pos.ne']

-- General classical diagonal generator: arbitrary positive atom weights and
-- arbitrary nonnegative rates, no assumptions about a special Nash/heat law.
def weightedMeasure (w : ℕ→ℝ) : Measure ℕ :=
  Measure.sum (fun i : ℕ => ENNReal.ofReal (w i) • Measure.dirac i)
def genericMass (w : ℕ→ℝ) (f : ℕ→ℝ) (i : ℕ) : ℝ := w i*f i
def genericSquare (w : ℕ→ℝ) (g : ℕ→ℝ) (i : ℕ) : ℝ := (g i)^2/w i
def genericEnergyTerm (w rates : ℕ→ℝ) (g : ℕ→ℝ) (i : ℕ) : ℝ :=
  rates i*genericSquare w g i

structure DiagonalConstruction (w rates : ℕ→ℝ) where
  M : FormModel ℕ
  measure_eq : M.μ=weightedMeasure w
  action : ∀ t≥0, ∀ f i, M.T t f i=Real.exp (-t*rates i)*f i
  L1_iff : ∀ f, L1OK M.μ f ↔ Summable (fun i => |genericMass w f i|)
  L2_iff : ∀ f, L2OK M.μ f ↔ Summable (genericSquare w (genericMass w f))
  norm1 : ∀ f, L1OK M.μ f → L1N M.μ f=∑' i, |genericMass w f i|
  norm2 : ∀ f, L2OK M.μ f → L2Sq M.μ f=∑' i, genericSquare w (genericMass w f) i
  domain : ∀ f, M.D f ↔ L2OK M.μ f ∧ Summable (genericEnergyTerm w rates (genericMass w f))
  energy : ∀ f, M.D f → M.E f=∑' i, genericEnergyTerm w rates (genericMass w f) i

def specialize_diagonal (a : ℝ) (A : DiagonalConstruction mu (lam a)) : AtomicRealization a :=
  ⟨A.M,A.measure_eq,A.action,A.L1_iff,A.L2_iff,A.norm1,A.norm2,A.domain,A.energy⟩

-- Arbitrary positive refresh rates on the standard fair product probability.
-- This is the general independent product/Walsh construction, not a
-- product-profile assertion. Each finite coordinate kernel is explicit.
def genRefresh (rates : ℕ→ℝ) (t : ℝ) (i : ℕ) : ℝ := Real.exp (-t*rates i)
def genKernel {m : ℕ} (rates : ℕ→ℝ) (t : ℝ) (b c : Bits m) : ℝ :=
  ∏ i : Fin m, factor (genRefresh rates t i) (b i) (c i)
def genCubeAction {m : ℕ} (rates : ℕ→ℝ) (t : ℝ) (g : Bits m→ℝ) (b : Bits m) : ℝ :=
  ∑ c, genKernel rates t b c*g c

structure RefreshConstruction (K : CoinFacts) (rates : ℕ→ℝ) where
  M : FormModel Omega
  same_measure : M.μ=K.μ
  conservative : ModelConservative M
  domain : ∀ f, M.D f ↔ L2OK K.μ f ∧ Summable (fun i => rates i*varP K.μ f i)
  energy : ∀ f, M.D f → M.E f=∑' i, rates i*varP K.μ f i
  cyl_action : ∀ t≥0, ∀ m (F : Bits m→ℝ),
    M.T t (cylFun F) =ᵐ[K.μ] cylFun (genCubeAction rates t (fun b => cubeW m*F b))
  approximation : ∀ t≥0, ∀ f, L2OK K.μ f → L1OK K.μ f →
    ∃ F : (m : ℕ) → Bits m → ℝ,
      Tendsto (fun m => L1N K.μ (cylFun (F m))) atTop (𝓝 (L1N K.μ f)) ∧
      Tendsto (fun m => L2Sq K.μ (M.T t (cylFun (F m)))) atTop (𝓝 (L2Sq K.μ (M.T t f)))

def specialize_refresh {K : CoinFacts} (a : ℝ) (B : RefreshConstruction K (rate a)) :
    CoinRealization a K :=
  ⟨B.M,B.same_measure,B.conservative,B.domain,B.energy,B.cyl_action,B.approximation⟩

-- Explicit inputs corresponding to classical constructions and previously
-- proved inequalities. No premise states a conclusion about these rates.
structure GeneralConstructionFacts where
  diag : ∀ w rates : ℕ→ℝ, (∀ i, 0<w i) → (∀ i, 0≤rates i) → Nonempty (DiagonalConstruction w rates)
  coins : CoinFacts
  refreshAll : ∀ rates : ℕ→ℝ, (∀ i, 0<rates i) → Nonempty (RefreshConstruction coins rates)
  ground : GroundStateFacts

def specializeInputs (K : GeneralConstructionFacts) : ClassicalConstructions where
  atomic a ha := by
    obtain ⟨A⟩ := K.diag mu (lam a) mu_pos (fun i => (lam_pos a i).le)
    exact ⟨specialize_diagonal a A⟩
  coins := K.coins
  product a ha := by
    obtain ⟨B⟩ := K.refreshAll (rate a) (rate_pos a)
    exact ⟨specialize_refresh a B⟩
  ground := K.ground

theorem full_literal_iii (K : GeneralConstructionFacts) (γ : ℝ) (hγ : 0<γ) :
    ∃ M : FormModel ℕ, Ultracontractive M ∧ SharpNash γ⁻¹ (modelNash M) ∧ SharpDoubleOrder γ (modelHeat M) :=
  original_iii (specializeInputs K) γ hγ

theorem full_literal_iv (K : GeneralConstructionFacts) (γ : ℝ) (hγ : 0<γ) (hγ' : γ<1) :
    ∃ M : FormModel Omega, Ultracontractive M ∧ ModelConservative M ∧
      SharpNash γ⁻¹ (modelNash M) ∧ SharpDoubleOrder (γ/(1-γ)) (modelHeat M) :=
  original_iv (specializeInputs K) γ hγ hγ'

theorem full_literal_v (K : GeneralConstructionFacts) (γ : ℝ) (hγ : 0<γ) :
    ∃ M : FormModel Omega, Ultracontractive M ∧ ModelConservative M ∧
      SharpNash (1+γ⁻¹) (modelNash M) ∧ SharpDoubleOrder γ (modelHeat M) :=
  original_v (specializeInputs K) γ hγ

theorem full_literal_H0 (K : GeneralConstructionFacts) :
    Tendsto (fun t : ℝ => H0 t/Real.exp (1/t-3)) (𝓝[>]0) (𝓝 1) :=
  original_H0 (specializeInputs K)

theorem exact_atomic_endpoint (K : GeneralConstructionFacts) (a : ℝ) (ha : 0<a) :
    ∃ M : FormModel ℕ, M.μ=atomMeasure ∧ Ultracontractive M ∧ SharpNash a (modelNash M) ∧
      Tendsto (fun t : ℝ => Real.log (Real.log (modelHeat M t))/t^(-a⁻¹)) (𝓝[>]0) (𝓝 ((2:ℝ)^(-a⁻¹))) := by
  obtain ⟨A⟩ := (specializeInputs K).atomic a ha
  have h := atomic_actual a ha A
  exact ⟨A.M,A.measure_eq,h.1,h.2.1,h.2.2.1⟩

theorem exact_product_endpoint (K : GeneralConstructionFacts) (a : ℝ) (ha : 1<a) :
    ∃ M : FormModel Omega, M.μ=K.coins.μ ∧ Ultracontractive M ∧ ModelConservative M ∧ SharpNash a (modelNash M) ∧
      Tendsto (fun t : ℝ => Real.log (Real.log (modelHeat M t))/t^(-(a-1)⁻¹)) (𝓝[>]0)
        (𝓝 (prodAlpha a*(2*a)^(-(a-1)⁻¹))) := by
  obtain ⟨B⟩ := (specializeInputs K).product a (by linarith)
  have h := product_actual a ha B
  exact ⟨B.M,B.same_measure,h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem full_attainable (K : GeneralConstructionFacts) (D : DirectSumFacts) (a γ : ℝ)
    (ha : 0<a) (hγ : 0<γ) (hlo : a⁻¹≤γ) (hhi : 1<a → γ≤(a-1)⁻¹) :
    ∃ M : FormModel (Sum ℕ Omega), Ultracontractive M ∧ SharpNash a (modelNash M) ∧ SharpDoubleOrder γ (modelHeat M) :=
  attainable_sufficient (specializeInputs K) D a γ ha hγ hlo hhi

theorem full_slow_product (K : GeneralConstructionFacts) (a : ℝ) (ha : 0<a) (ha' : a≤1) :
    ∃ B : FormModel Omega, ModelConservative B ∧ SharpNash a (modelNash B) ∧
      ∀ t>0, (a<1 ∨ (a=1 ∧ t≤1/2)) → ¬ BddAbove (modelHeatSet B t) :=
  slow_product_companion (specializeInputs K) a ha ha'
end BM


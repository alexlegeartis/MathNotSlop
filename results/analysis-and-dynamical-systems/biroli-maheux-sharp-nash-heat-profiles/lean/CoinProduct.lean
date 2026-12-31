import BitEntropy
import CubeHeat
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Pi
open Real Filter Set MeasureTheory Finset
open scoped Topology BigOperators
noncomputable section
namespace BM
abbrev Omega := ℕ → Bool
def prefixBits (m : ℕ) (ω : Omega) : Bits m := fun i => ω i
def flip (i : ℕ) (ω : Omega) : Omega := fun j => if j=i then !(ω j) else ω j
def norm1P (μ : Measure Omega) (f : Omega→ℝ) : ℝ := ∫ ω, |f ω| ∂μ
def normSqP (μ : Measure Omega) (f : Omega→ℝ) : ℝ := ∫ ω, (f ω)^2 ∂μ
def fiberVar (i : ℕ) (f : Omega→ℝ) (ω : Omega) : ℝ := varBit (f ω) (f (flip i ω))
def fiberEnt (i : ℕ) (f : Omega→ℝ) (ω : Omega) : ℝ := entBit (f ω) (f (flip i ω))
def fiberMean (i : ℕ) (f : Omega→ℝ) (ω : Omega) : ℝ := meanSq (f ω) (f (flip i ω))
def varP (μ : Measure Omega) (f : Omega→ℝ) (i : ℕ) : ℝ := ∫ ω, fiberVar i f ω ∂μ
def entP (μ : Measure Omega) (f : Omega→ℝ) (i : ℕ) : ℝ := ∫ ω, fiberEnt i f ω ∂μ
def energyP (μ : Measure Omega) (a : ℝ) (f : Omega→ℝ) : ℝ := ∑' i, rate a i*varP μ f i
def productDomain (μ : Measure Omega) (a : ℝ) (f : Omega→ℝ) : Prop :=
  Measurable f ∧ Integrable (fun ω => |f ω|) μ ∧ Integrable (fun ω => (f ω)^2) μ ∧
  Summable (fun i => rate a i*varP μ f i)
def entropyP (μ : Measure Omega) (f : Omega→ℝ) : ℝ :=
  ∫ ω, (f ω)^2*Real.log ((f ω)^2/normSqP μ f) ∂μ
def productNash (μ : Measure Omega) (a x : ℝ) : ℝ :=
  sInf {e | ∃ f, productDomain μ a f ∧ norm1P μ f≤1 ∧ normSqP μ f=x ∧ energyP μ a f=e}

-- Standard countable fair product measure, cylinder expectations, coordinate
-- flip invariance, entropy tensorization, and the source's Jensen estimate.
-- This interface does not contain any frequency, energy order or heat order.
structure CoinFacts where
  μ : Measure Omega
  prob : IsProbabilityMeasure μ
  prefix_meas : ∀ m, Measurable (prefixBits m)
  flip_meas : ∀ i, Measurable (flip i)
  flip_integral : ∀ i (f : Omega→ℝ), Integrable f μ →
    Integrable (fun ω => f (flip i ω)) μ ∧ (∫ ω, f (flip i ω) ∂μ)=(∫ ω, f ω ∂μ)
  cylinder : ∀ m (F : Bits m→ℝ),
    Integrable (fun ω => F (prefixBits m ω)) μ ∧
    (∫ ω, F (prefixBits m ω) ∂μ)=cubeW m*∑ b, F b
  tensorization : ∀ f : Omega→ℝ, Measurable f → Integrable (fun ω => (f ω)^2) μ →
    (∀ i, Integrable (fiberEnt i f) μ) → Summable (entP μ f) →
    Integrable (fun ω => (f ω)^2*Real.log ((f ω)^2/normSqP μ f)) μ ∧
    entropyP μ f≤∑' i, entP μ f i
  jensen : ∀ f : Omega→ℝ, Measurable f → Integrable (fun ω => |f ω|) μ →
    Integrable (fun ω => (f ω)^2) μ →
    Integrable (fun ω => (f ω)^2*Real.log ((f ω)^2/normSqP μ f)) μ →
    norm1P μ f≤1 → 0<normSqP μ f →
      normSqP μ f*Real.log (normSqP μ f)≤entropyP μ f

theorem fiber_mean_integral (K : CoinFacts) (f : Omega→ℝ)
    (hf : Integrable (fun ω => (f ω)^2) K.μ) (i : ℕ) :
    Integrable (fiberMean i f) K.μ ∧ (∫ ω, fiberMean i f ω ∂K.μ)=normSqP K.μ f := by
  obtain ⟨hi,he⟩ := K.flip_integral i (fun ω => (f ω)^2) hf
  unfold fiberMean meanSq
  have hh := hf.add hi
  constructor
  · exact hh.div_const 2
  · change (∫ ω, ((f ω)^2+(f (flip i ω))^2)/2 ∂K.μ)=_
    rw [integral_div,integral_add hf hi,he]
    unfold normSqP
    ring

theorem fiber_var_integrable (K : CoinFacts) (f : Omega→ℝ)
    (hfm : Measurable f) (hf : Integrable (fun ω => (f ω)^2) K.μ) (i : ℕ) :
    Integrable (fiberVar i f) K.μ := by
  have hm := (fiber_mean_integral K f hf i).1
  have hb : ∀ ω, 0≤fiberVar i f ω ∧ fiberVar i f ω≤fiberMean i f ω := by
    intro ω
    unfold fiberVar varBit fiberMean meanSq
    constructor
    · positivity
    · nlinarith [sq_nonneg (f ω+f (flip i ω))]
  have hme : Measurable (fiberVar i f) := by
    unfold fiberVar varBit
    have hh : Measurable (fun ω => f (flip i ω)) := hfm.comp (K.flip_meas i)
    exact ((hfm.sub hh).pow_const (2:ℕ)).div_const 4
  exact hm.mono' hme.aestronglyMeasurable (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb ω).1]; exact (hb ω).2)

theorem varP_nonneg (μ : Measure Omega) (f : Omega→ℝ) (i : ℕ) : 0≤varP μ f i := by
  unfold varP
  apply integral_nonneg
  intro ω
  unfold fiberVar varBit
  positivity

theorem fiber_entropy_integral (K : CoinFacts) (f : Omega→ℝ) (hfm : Measurable f)
    (hf : Integrable (fun ω => (f ω)^2) K.μ) (i : ℕ) :
    Integrable (fiberEnt i f) K.μ ∧ 0≤entP K.μ f i ∧
    entP K.μ f i≤Real.log 2*normSqP K.μ f ∧ entP K.μ f i≤4*varP K.μ f i := by
  have hm := fiber_mean_integral K f hf i
  have hv := fiber_var_integrable K f hfm hf i
  have hb : ∀ ω, 0≤fiberEnt i f ω ∧ fiberEnt i f ω≤Real.log 2*fiberMean i f ω ∧ fiberEnt i f ω≤4*fiberVar i f ω :=
    fun ω => bit_entropy_bounds (f ω) (f (flip i ω))
  have hme : Measurable (fiberEnt i f) := by
    unfold fiberEnt entBit meanSq
    have hh : Measurable (fun ω => f (flip i ω)) := hfm.comp (K.flip_meas i)
    have hA := hfm.pow_const (2:ℕ)
    have hB := hh.pow_const (2:ℕ)
    have hM := (hA.add hB).div_const 2
    exact ((hA.mul ((hA.div hM).log)).add (hB.mul ((hB.div hM).log))).div_const 2
  have hi := (hm.1.const_mul (Real.log 2)).mono' hme.aestronglyMeasurable (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb ω).1]; exact (hb ω).2.1)
  refine ⟨hi,integral_nonneg (fun ω => (hb ω).1),?_,?_⟩
  · have hh := integral_mono hi (hm.1.const_mul (Real.log 2)) (fun ω => (hb ω).2.1)
    rw [integral_const_mul,hm.2] at hh
    exact hh
  · have hh := integral_mono hi (hv.const_mul (4:ℝ)) (fun ω => (hb ω).2.2)
    rw [integral_const_mul] at hh
    exact hh

theorem product_entropy_split (K : CoinFacts) (a : ℝ) (ha : 0≤a) (f : Omega→ℝ)
    (hf : productDomain K.μ a f) (m : ℕ) :
    entropyP K.μ f≤(m:ℝ)*Real.log 2*normSqP K.μ f+4/rate a m*energyP K.μ a f ∧
    Integrable (fun ω => (f ω)^2*Real.log ((f ω)^2/normSqP K.μ f)) K.μ := by
  obtain ⟨hfm,h1,h2,hs⟩ := hf
  have hb := fun i => fiber_entropy_integral K f hfm h2 i
  have hpt : ∀ i, entP K.μ f i≤(4/rate a 0)*(rate a i*varP K.μ f i) := by
    intro i
    refine (hb i).2.2.2.trans ?_
    have hmono := rate_mono ha (Nat.zero_le i)
    have hnon := varP_nonneg K.μ f i
    have hq : 1≤rate a i/rate a 0 := (le_div_iff₀ (rate_pos a 0)).2 (by simpa using hmono)
    have hh := mul_le_mul_of_nonneg_right hq (show 0≤4*varP K.μ f i by positivity)
    calc
      4*varP K.μ f i=1*(4*varP K.μ f i) := by ring
      _≤_ := hh.trans_eq (by ring)
  have he : Summable (entP K.μ f) := Summable.of_nonneg_of_le (fun i => (hb i).2.1) hpt (hs.mul_left _)
  obtain ⟨hi,ht⟩ := K.tensorization f hfm h2 (fun i => (hb i).1) he
  refine ⟨?_,hi⟩
  have hsplit := he.sum_add_tsum_nat_add m
  have hlo : (∑ i∈Finset.range m, entP K.μ f i)≤(m:ℝ)*Real.log 2*normSqP K.μ f := by
    have hh := Finset.sum_le_sum (s := Finset.range m) (fun i _ => (hb i).2.2.1)
    simpa [nsmul_eq_mul,mul_assoc] using hh
  have htail : ∀ i, entP K.μ f (i+m) ≤4/rate a m*(rate a (i+m)*varP K.μ f (i+m)) := by
    intro i
    refine (hb (i+m)).2.2.2.trans ?_
    have hmono := rate_mono ha (Nat.le_add_left m i)
    have hnon := varP_nonneg K.μ f (i+m)
    have hq : 1≤rate a (i+m)/rate a m := (le_div_iff₀ (rate_pos a m)).2 (by simpa using hmono)
    have hh := mul_le_mul_of_nonneg_right hq (show 0≤4*varP K.μ f (i+m) by positivity)
    calc
      4*varP K.μ f (i+m)=1*(4*varP K.μ f (i+m)) := by ring
      _≤_ := hh.trans_eq (by ring)
  have hss := (summable_nat_add_iff m).2 hs
  have hee := (summable_nat_add_iff m).2 he
  have hhigh := hee.tsum_le_tsum htail (hss.mul_left _)
  rw [tsum_mul_left] at hhigh
  have hsplitE := hs.sum_add_tsum_nat_add m
  have hp : 0≤∑ i∈Finset.range m, rate a i*varP K.μ f i := Finset.sum_nonneg (fun i _ => mul_nonneg (rate_pos _ _).le (varP_nonneg _ _ _))
  have hq : (∑' i, rate a (i+m)*varP K.μ f (i+m))≤energyP K.μ a f := by unfold energyP; linarith
  have hr := mul_le_mul_of_nonneg_left hq ((show 0≤4/rate a m by exact div_nonneg (by norm_num) (rate_pos a m).le))
  linarith
end BM


import Numbers
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
noncomputable section
namespace FKS
open MeasureTheory Set Filter Finset
open scoped BigOperators ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

-- The count is unbounded, may be zero, and the sum is genuinely over the
-- first N terms on each sample point; j=0 denotes the first Borel variable.
def randomSum (N : Ω→ℕ) (Y : ℕ→Ω→ℕ) (ω : Ω) : ℕ :=
  ∑ j∈Finset.range (N ω), Y j ω

-- Every summand is positive almost surely from its prescribed Borel PMF.
-- No pointwise positivity or support restriction on the count is imposed.
theorem borel_ae_positive {μ : Measure Ω} [IsProbabilityMeasure μ]
    {lam : ℝ} {Y : ℕ→Ω→ℕ} (hY : ∀ j n, μ.real {ω|Y j ω=n}=borel lam n) :
    ∀ᵐ ω ∂μ, ∀ j,1≤Y j ω := by
  apply ae_all_iff.2
  intro j
  have hz : μ.real {ω|Y j ω=0}=0 := by simpa [borel] using hY j 0
  have hm := (measureReal_eq_zero_iff (μ:=μ) (s:={ω|Y j ω=0})).1 hz
  rw [ae_iff]
  have he : {ω | ¬1≤Y j ω}={ω|Y j ω=0} := by ext ω; simp <;> omega
  rwa [he]

theorem sum_ge_count {N : Ω→ℕ} {Y : ℕ→Ω→ℕ} {ω : Ω} (h : ∀j,1≤Y j ω) :
    N ω≤randomSum N Y ω := by
  unfold randomSum
  calc
    N ω=∑ j∈Finset.range (N ω),(1:ℕ) := by simp
    _≤_ := Finset.sum_le_sum (fun j _=>h j)

theorem one_sum_count_one {N : Ω→ℕ} {Y : ℕ→Ω→ℕ} {ω : Ω}
    (h : ∀j,1≤Y j ω) (h1 : randomSum N Y ω=1) :
    N ω=1 := by
  have hh:=sum_ge_count (N:=N) h
  rw [h1] at hh
  by_contra hn
  have h0 : N ω=0 := by omega
  simp [randomSum,h0] at h1

theorem on_count_one {N : Ω→ℕ} {Y : ℕ→Ω→ℕ} {ω : Ω} (h : N ω=1) :
    randomSum N Y ω=Y 0 ω := by simp [randomSum,h]

theorem count_one_positive {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Ω→ℕ} {Y : ℕ→Ω→ℕ} (hPos : ∀ᵐ ω ∂μ,∀j,1≤Y j ω)
    (hp : 0<μ.real {ω|randomSum N Y ω=1}) :
    0<μ.real {ω|N ω=1} := by
  let A : Set Ω := {ω|randomSum N Y ω=1}
  let B : Set Ω := {ω|N ω=1}
  have sub : A ≤ᵐ[μ] B := by
    filter_upwards [hPos] with ω hw
    change (randomSum N Y ω=1)→N ω=1
    exact one_sum_count_one hw
  have hh : μ.real A≤μ.real B := ENNReal.toReal_mono (measure_ne_top μ B) (measure_mono_ae sub)
  exact hp.trans_le hh

-- The event-factorization assumption is strictly weaker than independence
-- of the count and the entire independent identically distributed sequence;
-- only count=1 and the first Borel variable are used.
def CountOneFactorization (μ : Measure Ω) (N : Ω→ℕ) (Y : ℕ→Ω→ℕ) : Prop :=
  ∀ n : ℕ, μ.real {ω|N ω=1 ∧ Y 0 ω=n} =
    μ.real {ω|N ω=1} * μ.real {ω|Y 0 ω=n}

theorem count_one_dominates {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Ω→ℕ} {Y : ℕ→Ω→ℕ} (hind : CountOneFactorization μ N Y) (n : ℕ) :
    μ.real {ω|N ω=1}*μ.real {ω|Y 0 ω=n}≤μ.real {ω|randomSum N Y ω=n} := by
  have hs : {ω|N ω=1 ∧ Y 0 ω=n}⊆{ω|randomSum N Y ω=n} := by
    intro ω hw
    exact (on_count_one hw.1).trans hw.2
  have hh := measureReal_mono (μ:=μ) hs
  rwa [hind n] at hh

-- The complete original answer, for every negative integer k, theta>0,
-- lambda in (0,1), and arbitrary probability space and nonnegative count.
-- This is stronger than the original iid + independent count requirements.
theorem no_compound_borel {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ lam : ℝ} (hθ : 0<θ) (hlam : 0<lam) (hlam1 : lam<1) {k : ℤ} (hk : k<0)
    (N : Ω→ℕ) (Y : ℕ→Ω→ℕ)
    (hY : ∀ j n, μ.real {ω|Y j ω=n}=borel lam n)
    (hind : CountOneFactorization μ N Y)
    (hX : ∀ n, μ.real {ω|randomSum N Y ω=n}=mass θ lam k n) : False := by
  have hk' : k≤ -1 := by omega
  have hp : 0<μ.real {ω|randomSum N Y ω=1} := by rw [hX]; exact mass_pos hθ hlam hlam1 hk' 1
  have hPos:=borel_ae_positive hY
  have hq:=count_one_positive hPos hp
  obtain ⟨n,hn,hs⟩:=mass_not_dominating hθ hlam hlam1 hk' hq
  have hh:=count_one_dominates hind n
  rw [hX,hY] at hh
  exact (not_lt_of_ge hh) hs

-- Existence statement with measurable random variables, as in the actual
-- probabilistic question. The preceding theorem already excludes the
-- weaker class without measurability assumptions.
theorem no_measurable_compound_borel {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ lam : ℝ} (hθ : 0<θ) (hlam : 0<lam) (hlam1 : lam<1) {k : ℤ} (hk : k<0) :
    ¬ ∃ (N : Ω→ℕ) (Y : ℕ→Ω→ℕ), Measurable N ∧ (∀j,Measurable (Y j)) ∧
       (∀j n, μ.real {ω|Y j ω=n}=borel lam n) ∧ CountOneFactorization μ N Y ∧
       (∀n, μ.real {ω|randomSum N Y ω=n}=mass θ lam k n) := by
  rintro ⟨N,Y,_,_,hY,hind,hX⟩
  exact no_compound_borel hθ hlam hlam1 hk N Y hY hind hX

-- Exact finite-event formulation of independence of the sequence and of
-- its independent count, specialized to natural-valued random variables.
-- These conditions hold for every iid sequence independent of N.
def IIDCountEvents (μ : Measure Ω) (N : Ω→ℕ) (Y : ℕ→Ω→ℕ) : Prop :=
  (∀ (J : Finset ℕ) (v : ℕ→ℕ),
    μ.real {ω|∀j∈J,Y j ω=v j}=∏ j∈J, μ.real {ω|Y j ω=v j}) ∧
  ∀ (m : ℕ) (J : Finset ℕ) (v : ℕ→ℕ),
    μ.real {ω|N ω=m ∧ ∀j∈J,Y j ω=v j} =
      μ.real {ω|N ω=m}*μ.real {ω|∀j∈J,Y j ω=v j}

theorem iid_count_factorizes {μ : Measure Ω} {N : Ω→ℕ} {Y : ℕ→Ω→ℕ}
    (h : IIDCountEvents μ N Y) : CountOneFactorization μ N Y := by
  intro n
  simpa using h.2 1 {0} (fun _=>n)

theorem no_original_iid {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ lam : ℝ} (hθ : 0<θ) (hlam : 0<lam) (hlam1 : lam<1) {k : ℤ} (hk : k<0) :
    ¬ ∃ (N : Ω→ℕ) (Y : ℕ→Ω→ℕ), Measurable N ∧ (∀j,Measurable (Y j)) ∧
      (∀j n, μ.real {ω|Y j ω=n}=borel lam n) ∧ IIDCountEvents μ N Y ∧
      (∀n, μ.real {ω|randomSum N Y ω=n}=mass θ lam k n) := by
  rintro ⟨N,Y,_,_,hY,hind,hX⟩
  exact no_compound_borel hθ hlam hlam1 hk N Y hY (iid_count_factorizes hind) hX

-- Normalizing series is summable, finite and strictly positive, and the
-- exact positive masses sum to one unconditionally.
theorem fks_law_valid {θ lam : ℝ} (hθ : 0<θ) (hlam : 0<lam) (hlam1 : lam<1) {k : ℤ} (hk : k<0) :
    Summable (weight θ lam k) ∧ 0<normalizer θ lam k ∧ HasSum (mass θ lam k) 1 ∧
      ∀n,0<mass θ lam k n := by
  have hk' : k≤ -1 := by omega
  exact ⟨weight_summable hθ hlam hlam1 hk',normalizer_pos hθ hlam hlam1 hk',
    mass_sums_one hθ hlam hlam1 hk',mass_pos hθ hlam hlam1 hk'⟩

#print axioms FKS.borel_ae_positive
#print axioms FKS.count_one_positive
#print axioms FKS.count_one_dominates
#print axioms FKS.no_compound_borel
#print axioms FKS.no_measurable_compound_borel
#print axioms FKS.fks_law_valid

#print axioms FKS.iid_count_factorizes
#print axioms FKS.no_original_iid

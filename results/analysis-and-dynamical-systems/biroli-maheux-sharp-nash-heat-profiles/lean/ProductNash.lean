import CoinTest
import AtomicNash
open Real Filter Set MeasureTheory Finset
open scoped Topology BigOperators
noncomputable section
namespace BM
def log2 : ℝ := Real.log 2
theorem log2_pos : 0<log2 := Real.log_pos (by norm_num)
theorem log2_le_one : log2≤1 := by unfold log2; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
def lowBits (r : ℝ) : ℕ := ⌊r/(2*log2)⌋₊
def highBits (r : ℝ) : ℕ := ⌈r/log2⌉₊
def Kbits : ℝ := 1/log2+1
theorem Kbits_pos : 0<Kbits := by unfold Kbits; exact add_pos (by positivity [log2_pos]) (by norm_num)
theorem lowBits_bound {r : ℝ} (hr : 0≤r) : (lowBits r:ℝ)*log2≤r/2 := by
  have hh := Nat.floor_le (show 0≤r/(2*log2) by positivity [log2_pos])
  change (lowBits r:ℝ)≤r/(2*log2) at hh
  have h := (le_div_iff₀ (show 0<2*log2 by positivity [log2_pos])).1 hh
  nlinarith
theorem lowBits_index {r : ℝ} (hr : 0≤r) : r/2≤ index (lowBits r) := by
  have hh := Nat.lt_floor_add_one (r/(2*log2))
  change r/(2*log2)< index (lowBits r) at hh
  have hm := (div_lt_iff₀ (show 0<2*log2 by positivity [log2_pos])).1 hh
  have hmul := mul_le_mul_of_nonneg_right log2_le_one (index_pos (lowBits r)).le
  nlinarith
theorem highBits_bound {r : ℝ} (hr : 1≤r) : (highBits r:ℝ)≤Kbits*r := by
  have h := Nat.ceil_lt_add_one (show 0≤r/log2 by positivity [log2_pos])
  change (highBits r:ℝ)<r/log2+1 at h
  unfold Kbits
  rw [add_mul,one_mul,one_div,mul_comm log2⁻¹ r,←div_eq_mul_inv]
  linarith
theorem highBits_mass {r : ℝ} : Real.exp r*cubeW (highBits r)≤1 := by
  have h := Nat.le_ceil (r/log2)
  change r/log2≤(highBits r:ℝ) at h
  have hh := (div_le_iff₀ log2_pos).1 h
  have he := Real.exp_le_exp.mpr hh
  unfold log2 at he
  rw [mul_comm (↑(highBits r):ℝ) (Real.log 2),Real.exp_mul,Real.exp_log (by norm_num : (0:ℝ)<2),Real.rpow_natCast] at he
  unfold cubeW
  rw [←div_eq_mul_inv]
  exact (div_le_one (by positivity)).2 he

theorem productNash_bounds (K : CoinFacts) (a : ℝ) (ha : 0<a) :
    ∀ᶠ r : ℝ in atTop,
      exponentialNash a r/(8*(2:ℝ)^a)≤productNash K.μ a (Real.exp r) ∧
      productNash K.μ a (Real.exp r)≤(Kbits*(2:ℝ)^a)*exponentialNash a r := by
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (Kbits+1+Real.exp 1)] with r hr hrr
  have hr0 : 0≤r := by linarith
  let m := lowBits r
  let n := highBits r
  have hm := lowBits_bound hr0
  have hL := atom_rate_lower a ha hr m (lowBits_index hr0)
  have hn := highBits_bound (show 1≤r by linarith)
  have hnL : index n+Real.exp 1≤r^2 := by
    unfold index
    change (highBits r:ℝ)+1+Real.exp 1≤r^2
    nlinarith [mul_nonneg (show 0≤r-1 by linarith) (show 0≤1+Real.exp 1 by linarith [Real.exp_pos 1]),
      mul_nonneg hr0 (show 0≤r-Kbits-1-Real.exp 1 by linarith)]
  have hU := atom_rate_upper a ha hr n hnL
  obtain ⟨f,hf,hf1,hf2,hfe⟩ := product_test K a (Real.exp r) (Real.exp_nonneg _) n highBits_mass
  let S := {e | ∃ f, productDomain K.μ a f ∧ norm1P K.μ f≤1 ∧ normSqP K.μ f=Real.exp r ∧ energyP K.μ a f=e}
  have hne : S.Nonempty := ⟨_,f,hf,hf1,hf2,rfl⟩
  have hlo : ∀ e∈S, exponentialNash a r/(8*(2:ℝ)^a)≤e := by
    rintro e ⟨g,hg,h1,h2,hE⟩
    obtain ⟨hent,hi⟩ := product_entropy_split K a ha.le g hg m
    have hj := K.jensen g hg.1 hg.2.1 hg.2.2.1 hi h1 (by rw [h2]; exact Real.exp_pos _)
    rw [h2,Real.log_exp] at hj
    rw [h2,hE] at hent
    have hm' := mul_le_mul_of_nonneg_right hm (Real.exp_nonneg r)
    change (m:ℝ)*log2≤r/2 at hm
    change (m:ℝ)*log2*Real.exp r≤(r/2)*Real.exp r at hm'
    change entropyP K.μ g≤(m:ℝ)*log2*Real.exp r+4/rate a m*e at hent
    have hhalf : Real.exp r*r/2≤4/rate a m*e := by linarith
    have hrate := rate_pos a m
    have he : Real.exp r*r*rate a m/8≤e := by
      have hh := (mul_le_mul_iff_right₀ hrate).2 hhalf
      have heq : rate a m*(4/rate a m*e)=4*e := by field_simp [hrate.ne']
      rw [heq] at hh
      nlinarith
    have hh := mul_le_mul_of_nonneg_left hL (show 0≤Real.exp r*r by positivity)
    have heq : exponentialNash a r/(8*(2:ℝ)^a)=Real.exp r*r*((Real.log r)^a/(2:ℝ)^a)/8 := by
      unfold exponentialNash
      field_simp [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) a |>.ne'] <;> ring
    rw [heq]
    linarith
  have hbb : BddBelow S := ⟨_,hlo⟩
  refine ⟨le_csInf hne hlo,?_⟩
  have hs := csInf_le hbb (show energyP K.μ a f∈S from ⟨f,hf,hf1,hf2,rfl⟩)
  have hsum : (∑ i∈Finset.range n,rate a i)≤(n:ℝ)*((2:ℝ)^a*(Real.log r)^a) := by
    have hh := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
      (rate_mono ha.le (le_of_lt (Finset.mem_range.mp hi))).trans hU)
    simpa [nsmul_eq_mul] using hh
  have hnon : 0≤(2:ℝ)^a*(Real.log r)^a := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hn' := mul_le_mul_of_nonneg_right hn hnon
  have htot := mul_le_mul_of_nonneg_left (hsum.trans hn') (show 0≤Real.exp r/2 by positivity)
  have h0 : 0≤Real.exp r*(Kbits*r*((2:ℝ)^a*(Real.log r)^a)) :=
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg (mul_nonneg Kbits_pos.le hr0) hnon)
  rw [hfe] at hs
  unfold productNash exponentialNash
  change sInf S≤_
  nlinarith only [hs,htot,h0]
end BM


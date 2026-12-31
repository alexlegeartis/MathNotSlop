import Measure
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds

namespace MS
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

def tailBound (m n : ℕ) : ℝ := (1/2:ℝ)^(n/m)
def massBound (m n : ℕ) : ℝ :=
  2*((2*(n+3).choose 3+1:ℕ):ℝ)*tailBound m n

theorem floor_div_tendsto {m : ℕ} (hm : 0<m) :
    Tendsto (fun n : ℕ => n/m) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  exact eventually_atTop.mpr ⟨N*m,fun n hn => (Nat.le_div_iff_mul_le hm).mpr hn⟩

theorem tailBound_tendsto {m : ℕ} (hm : 0<m) :
    Tendsto (tailBound m) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).comp (floor_div_tendsto hm)

/-- A polynomial times the geometric bound tends to zero, with the exact
integer block exponent n/m. -/
theorem massBound_tendsto {m : ℕ} (hm : 0<m) :
    Tendsto (massBound m) atTop (𝓝 0) := by
  have ht0 := tendsto_pow_const_mul_const_pow_of_lt_one 3
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  have ht1 := ht0.comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun k : ℕ => ((k:ℝ)+1)^3*(1/2:ℝ)^k) atTop (𝓝 0) := by
    convert ht1.const_mul 2 using 1
    · funext k
      change ((k:ℝ)+1)^3*(1/2:ℝ)^k=2*((((k+1:ℕ):ℝ))^3*(1/2:ℝ)^(k+1))
      push_cast
      rw [pow_succ]
      ring
    · norm_num
  have ht3 := ht2.comp (floor_div_tendsto hm)
  have ht4 : Tendsto (fun n : ℕ => 6*((m:ℝ)+3)^3*(((n/m:ℕ):ℝ)+1)^3*(1/2:ℝ)^(n/m)) atTop (𝓝 0) := by
    convert ht3.const_mul (6*((m:ℝ)+3)^3) using 1
    · funext n; simp only [Function.comp_apply]; ring
    · norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht4
  · intro n
    unfold massBound tailBound
    positivity
  · intro n
    let k := n/m
    have H := Nat.mod_add_div n m
    have H' := Nat.mod_lt n hm
    have hn' : n<m*(k+1) := by
      change n<m*(n/m+1)
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have hn'' : (n:ℝ)+3≤((m:ℝ)+3)*((k:ℝ)+1) := by
      have hh : (n:ℝ) < (m:ℝ)*((k:ℝ)+1) := by exact_mod_cast hn'
      have hk : 0≤(k:ℝ) := Nat.cast_nonneg _
      nlinarith
    have hc : ((n+3).choose 3 : ℝ) ≤ ((n:ℝ)+3)^3 := by
      exact_mod_cast (Nat.choose_le_pow (n+3) 3)
    have hpow : ((n:ℝ)+3)^3≤(((m:ℝ)+3)*((k:ℝ)+1))^3 :=
      pow_le_pow_left₀ (by positivity) hn'' 3
    rw [mul_pow] at hpow
    have h1 : 1≤((n:ℝ)+3)^3 := by
      have h := pow_le_pow_left₀ (show 0≤(1:ℝ) by norm_num)
        (show 1≤(n:ℝ)+3 by linarith [Nat.cast_nonneg (α:=ℝ) n]) 3
      simpa using h
    have hC : 2*((2*(n+3).choose 3+1:ℕ):ℝ)≤6*((m:ℝ)+3)^3*((k:ℝ)+1)^3 := by
      push_cast
      linarith
    unfold massBound tailBound
    exact mul_le_mul_of_nonneg_right hC (by positivity)

/-- The literal countable carrier in the theorem, not an arbitrary set. -/
def carrier (P : Param) : Set ℝ := ⋃ n : ℕ, (↑(cuts P n) : Set ℝ)
theorem carrier_countable (P : Param) : (carrier P).Countable :=
  countable_iUnion (fun n => (cuts P n).finite_toSet.countable)

/-- A common countable carrier follows from the uniform complement estimates;
the monotone measure argument was independently suggested by collaborator VI. -/
theorem carrier_full_of_bound (P : Param) {m : ℕ} (hm : 0<m)
    (h : ∀ n, μ P (↑(cuts P n) : Set ℝ)ᶜ≤ENNReal.ofReal (massBound m n)) :
    μ P (carrier P)ᶜ=0 := by
  apply le_antisymm _ bot_le
  have ht : Tendsto (fun n => ENNReal.ofReal (massBound m n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (massBound_tendsto hm)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  exact Eventually.of_forall fun n =>
    (measure_mono (compl_subset_compl.mpr (subset_iUnion (fun k => (↑(cuts P k) : Set ℝ)) n))).trans (h n)

/-- Pure atomicity in the precise form of concentration on the actual
countable displacement carrier. This yields mutual singularity to volume. -/
theorem μ_countably_carried (P : Param) : μ P (carrier P)ᶜ=0 := by
  obtain ⟨m,hm,_,herr⟩ := uniform_geometric_error P
  exact carrier_full_of_bound P hm (fun n => cut_measure_le P m n (herr n))

theorem μ_singular (P : Param) : μ P ⟂ₘ (volume : Measure ℝ) := by
  refine ⟨(carrier P)ᶜ,(carrier_countable P).measurableSet.compl,μ_countably_carried P,?_⟩
  rw [compl_compl]
  exact (carrier_countable P).measure_zero volume

/-- Literal a.e. derivative zero, not just almost-everywhere non-atomicity.
Mathlib's monotone differentiation theorem identifies the ordinary
derivative with the RN density of the actual Stieltjes measure. -/
theorem derivative_zero (P : Param) : ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt (w P) 0 x := by
  have hd := (w_profile P).mono.ae_hasDerivAt
  have hsing := (μ_singular P).rnDeriv_ae_eq_zero
  filter_upwards [hd,hsing] with x hx hzero
  change HasDerivAt (w P) ((μ P).rnDeriv volume x).toReal x at hx
  simpa [hzero] using hx

theorem deriv_zero_ae (P : Param) : ∀ᵐ x ∂(volume : Measure ℝ), deriv (w P) x=0 :=
  (derivative_zero P).mono (fun _ hx => hx.deriv)

/-- Exact main theorem, including the sharper quantitative measure bound. -/
theorem atomic_main (P : Param) :
    ∃ m : ℕ, 0<m ∧
      (∀ n x, 0≤w P x-v P n x ∧ w P x-v P n x≤tailBound m n) ∧
      (∀ n, μ P (↑(cuts P n) : Set ℝ)ᶜ≤ENNReal.ofReal (massBound m n)) ∧
      (carrier P).Countable ∧ μ P (carrier P)ᶜ=0 ∧
      ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt (w P) 0 x := by
  obtain ⟨m,hm,_,herr⟩ := uniform_geometric_error P
  exact ⟨m,hm,herr,fun n => cut_measure_le P m n (herr n),carrier_countable P,
    μ_countably_carried P,derivative_zero P⟩

end
end MS

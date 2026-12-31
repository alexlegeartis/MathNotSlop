import Atomic
open Real Filter Set
open scoped Topology
noncomputable section
namespace BM
theorem log_index_lower {r : ℝ} (hr : 4≤r) (i : ℕ) (hi : r/2≤ index i) :
    Real.log r/2≤Real.log (index i+Real.exp 1) := by
  have hp : 0<r := by linarith
  have hsq : r≤(index i+Real.exp 1)^2 := by
    have hh : r/2≤ index i+Real.exp 1 := by linarith [Real.exp_pos 1]
    have hq : r/2*r/2≤(index i+Real.exp 1)^2 := by nlinarith [mul_nonneg (show 0≤ index i+Real.exp 1-r/2 by linarith) (show 0≤ index i+Real.exp 1+r/2 by linarith)]
    nlinarith [mul_nonneg (show 0≤r by linarith) (show 0≤r-4 by linarith)]
  have hh := Real.log_le_log hp hsq
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith

theorem log_index_upper {r : ℝ} (hr : 4≤r) (i : ℕ) (hi : index i+Real.exp 1≤r^2) :
    Real.log (index i+Real.exp 1)≤2*Real.log r := by
  have hh := Real.log_le_log (show 0< index i+Real.exp 1 by linarith [index_pos i,Real.exp_pos 1]) hi
  rwa [Real.log_pow, Nat.cast_ofNat] at hh

theorem atom_rate_lower (a : ℝ) (ha : 0<a) {r : ℝ} (hr : 4≤r) (i : ℕ)
    (hi : r/2≤ index i) : 
    (Real.log r)^a/(2:ℝ)^a ≤ rate a i := by
  have hlog : 0≤Real.log r := Real.log_nonneg (by linarith)
  rw [←Real.div_rpow hlog (by norm_num)]
  exact Real.rpow_le_rpow (by positivity) (log_index_lower hr i hi) ha.le

theorem atom_rate_upper (a : ℝ) (ha : 0<a) {r : ℝ} (hr : 4≤r) (i : ℕ)
    (hi : index i+Real.exp 1≤r^2) : rate a i≤(2:ℝ)^a*(Real.log r)^a := by
  have hlog : 0≤Real.log r := Real.log_nonneg (by linarith)
  rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤2) hlog]
  exact Real.rpow_le_rpow (le_of_lt (log_index_pos i)) (log_index_upper hr i hi) ha.le

theorem cutoff_low : ∀ᶠ r : ℝ in atTop,
    Z*Real.exp (index ⌊r/2⌋₊)≤Real.exp r/2 := by
  have he : Tendsto (fun r : ℝ => Real.exp (r/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (by simpa [div_eq_mul_inv,mul_comm] using ((tendsto_id (α := ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)))
  filter_upwards [eventually_ge_atTop (0:ℝ),(tendsto_atTop.1 he) (2*Z*Real.exp 1)] with r hr hE
  have hm : index ⌊r/2⌋₊≤r/2+1 := by unfold index; linarith [Nat.floor_le (show 0≤r/2 by positivity)]
  have hmexp := Real.exp_le_exp.mpr hm
  have hh := mul_le_mul_of_nonneg_left hmexp (le_of_lt Z_pos)
  rw [Real.exp_add] at hh
  have h := mul_le_mul_of_nonneg_right hE (Real.exp_nonneg (r/2))
  have heq : Real.exp (r/2)*Real.exp (r/2)=Real.exp r := by rw [←Real.exp_add]; congr 1; ring
  -- avoid rewriting the two exponentials before the inequality is arranged
  have h2 : (2*Z*Real.exp 1)*Real.exp (r/2)≤Real.exp r := by
    rw [←heq]; exact mul_le_mul_of_nonneg_right hE (Real.exp_nonneg _)
  nlinarith only [hh,h2]

theorem cutoff_high : ∀ᶠ r : ℝ in atTop, Real.exp r*mu ⌈2*r⌉₊≤1 := by
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (tendsto_atTop.1 Real.tendsto_exp_atTop) (1/Z)] with r hr hz
  have hm : 2*r≤ index ⌈2*r⌉₊ := by unfold index; linarith [Nat.le_ceil (2*r)]
  unfold mu
  rw [←mul_div_assoc,←Real.exp_add]
  apply (div_le_iff₀ Z_pos).2
  rw [one_mul]
  have hE : Real.exp (r+-index ⌈2*r⌉₊)≤Real.exp (-r) := Real.exp_le_exp.mpr (by linarith)
  refine hE.trans ?_
  rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) Z_pos]
  simpa [one_div] using hz

theorem atomicNash_bounds (a : ℝ) (ha : 0<a) :
    ∀ᶠ r : ℝ in atTop,
      exponentialNash a r/(4*(2:ℝ)^a)≤atomicNash a (Real.exp r) ∧
      atomicNash a (Real.exp r)≤3*(2:ℝ)^a*exponentialNash a r := by
  filter_upwards [eventually_ge_atTop (4:ℝ), eventually_ge_atTop (Real.exp 1+2),
    cutoff_low,cutoff_high] with r hr hr' hlo hhi
  let m := ⌊r/2⌋₊
  let n := ⌈2*r⌉₊
  have hm : r/2≤ index m := by unfold index m; linarith [Nat.lt_floor_add_one (r/2)]
  have hn : index n≤3*r := by
    unfold index n
    linarith [Nat.ceil_lt_add_one (show 0≤2*r by linarith)]
  have hnlog : index n+Real.exp 1≤r^2 := by
    have : index n≤2*r+2 := by unfold index n; linarith [Nat.ceil_lt_add_one (show 0≤2*r by linarith)]
    nlinarith [mul_nonneg (show 0≤r by linarith) (show 0≤r-3 by linarith)]
  have hL : (r/2)*((Real.log r)^a/(2:ℝ)^a)≤lam a m := by
    exact mul_le_mul hm (atom_rate_lower a ha hr m hm) (div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (Real.rpow_nonneg (by norm_num) _)) (le_of_lt (index_pos m))
  have hU : lam a n≤(3*r)*((2:ℝ)^a*(Real.log r)^a) := by
    exact mul_le_mul hn (atom_rate_upper a ha hr n hnlog) (le_of_lt (rate_pos a n)) (by linarith)
  obtain ⟨g,hg,h1,h2,hE⟩ := atom_test a (Real.exp r) (Real.exp_nonneg _) n hhi
  let S := {e | ∃ g, atomicDomain a g ∧ absMass g≤1 ∧ squareNorm g=Real.exp r ∧ atomicEnergy a g=e}
  have hhne : S.Nonempty := ⟨atomicEnergy a g,g,hg,h1,h2,rfl⟩
  have hlower : ∀ e∈S, exponentialNash a r/(4*(2:ℝ)^a)≤e := by
    rintro e ⟨f,hf,hf1,hf2,hfe⟩
    have hs := atomic_split a ha.le f hf hf1 m
    rw [hf2,hfe] at hs
    have hhalf : Real.exp r/2≤e/lam a m := by linarith
    have hp := (le_div_iff₀ (lam_pos a m)).1 hhalf
    have hp' := mul_le_mul_of_nonneg_left hL (show 0≤Real.exp r/2 by positivity)
    have h := hp'.trans hp
    have heq : exponentialNash a r/(4*(2:ℝ)^a)=(Real.exp r/2)*((r/2)*((Real.log r)^a/(2:ℝ)^a)) := by
      unfold exponentialNash
      field_simp [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) a |>.ne'] <;> ring
    rw [heq]
    exact h
  have hbb : BddBelow S := ⟨exponentialNash a r/(4*(2:ℝ)^a),hlower⟩
  constructor
  · exact le_csInf hhne hlower
  · have hs := csInf_le hbb (show atomicEnergy a g∈S from ⟨g,hg,h1,h2,rfl⟩)
    have h := mul_le_mul_of_nonneg_left hU (Real.exp_nonneg r)
    rw [hE] at hs
    unfold atomicNash exponentialNash
    change sInf S≤_
    nlinarith only [hs,h]
end BM


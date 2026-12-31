import Grid
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
namespace Katai
noncomputable section

theorem volume_le_cover {E : Set ℝ} {s : ℝ} {F : Finset ℝ} (hs : 0≤s) (hc : Covers E s F) :
    volume E≤ENNReal.ofReal ((F.card:ℝ)*s) := by
  have hsub : E⊆⋃ a∈F,Icc a (a+s) := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := hc x hx
    exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,hxa⟩⟩
  calc
    volume E≤volume (⋃ a∈F,Icc a (a+s)) := measure_mono hsub
    _ ≤ ∑ a∈F, volume (Icc a (a+s)) := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal ((F.card:ℝ)*s) := by
      simp only [Real.volume_Icc,add_sub_cancel_left,Finset.sum_const,nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

theorem exists_dyadic_block {c : ℝ} (hc : 0<c) :
    ∃ m : ℕ,1≤m ∧ (2:ℝ)⁻¹^m < c/3 := by
  have h2 : (1:ℝ)<2 := by norm_num
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max 1 (3/c)) h2
  have hm1 : 1≤m := by
    by_contra! h
    have he : m=0 := by omega
    rw [he,pow_zero] at hm
    exact (not_lt_of_ge (le_max_left _ _)) hm
  have hpow : 0<(2:ℝ)^m := by positivity
  have h3 := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hm)
  refine ⟨m,hm1,?_⟩
  rw [inv_pow,←one_div]
  apply (div_lt_iff₀ hpow).mpr
  linarith only [h3]

theorem dyadic_N_ge_two {m : ℕ} (hm : 1≤m) : 2≤(2:ℕ)^m := by
  have hh : (2:ℕ)^1≤2^m := pow_le_pow_right' (by norm_num : (1:ℕ)≤2) hm
  simpa using hh

theorem dyadic_small {c : ℝ} {m : ℕ} (h : (2:ℝ)⁻¹^m<c/3) :
    (((2:ℕ)^m : ℕ):ℝ)⁻¹<c/3 := by
  simpa [Nat.cast_pow,←inv_pow] using h

theorem volume_zero_from_porosity {E : Set ℝ} {M c : ℝ} (hM : 0<M) (hE : E⊆Icc 0 M)
    (por : UniformPorous E M c) {N : ℕ} (hN : 2≤N)
    (hsmall : (N:ℝ)⁻¹<c/3) : volume E=0 := by
  let r : ℝ := ((N-1:ℕ):ℝ)/(N:ℝ)
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have h1N : 1≤N := by omega
  have hsub : ((N-1:ℕ):ℝ)=(N:ℝ)-1 := by exact_mod_cast (Nat.cast_sub h1N (R:=ℝ))
  have hr0 : 0≤r := by unfold r; positivity
  have hr1 : r<1 := by
    unfold r
    rw [hsub]
    exact (div_lt_one hNp).mpr (by linarith)
  have hlim0 : Tendsto (fun j : ℕ=>r^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hr0])
  have hlim : Tendsto (fun j : ℕ=>ENNReal.ofReal (M*r^j)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim0.const_mul M)
    simpa [Function.comp_def] using h
  have hbound (j : ℕ) : volume E≤ENNReal.ofReal (M*r^j) := by
    obtain ⟨F,hF,hcov,_⟩ := level_covers hM hE por hN hsmall j
    have hs := gridWidth_pos hM (show 0<N by omega) j
    have hcast : (F.card:ℝ)≤((N-1:ℕ):ℝ)^j := by exact_mod_cast hF
    have hh := volume_le_cover hs.le hcov
    apply hh.trans
    apply ENNReal.ofReal_le_ofReal
    unfold r
    rw [div_pow]
    calc
      _ ≤ ((N-1:ℕ):ℝ)^j*gridWidth M N j := mul_le_mul_of_nonneg_right hcast hs.le
      _ = _ := by unfold gridWidth; ring
  exact le_antisymm (ge_of_tendsto' hlim hbound) bot_le

theorem agreement_volume_zero {q a b : ℝ} (hq : 1<q) (ha : Admissible q a)
    (hb : Admissible q b) (hab : a<b) (ta tb : Bool) :
    volume (agreement q a b ta tb)=0 := by
  obtain ⟨m,hm,hsmall⟩ := exists_dyadic_block (porosityConstant_pos hq hab)
  exact volume_zero_from_porosity (L_pos hq) (fun _ hx=>hx.1)
    (agreement_porous hq ha hb hab ta tb) (dyadic_N_ge_two hm) (dyadic_small hsmall)

#print axioms agreement_volume_zero
end
end Katai

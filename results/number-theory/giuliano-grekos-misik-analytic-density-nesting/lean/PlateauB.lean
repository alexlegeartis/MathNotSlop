import PlateauA

open Filter Set Finset Real
open scoped Topology
namespace Density

noncomputable section

def windowWeight (C : Clock) (t : ℝ) (n N i : ℕ) :=
  if i∈Finset.Ico n N then gammaWeight C t i else 0

theorem window_hasSum (C : Clock) (t : ℝ) (n N : ℕ) :
    HasSum (windowWeight C t n N) (∑ i∈Finset.Ico n N,gammaWeight C t i) := by
  have hh : HasSum (windowWeight C t n N) (∑ i∈Finset.Ico n N,windowWeight C t n N i) :=
    hasSum_sum_of_ne_finset_zero (fun i hi => by simp only [windowWeight,if_neg hi])
  convert hh using 1
  apply sum_congr rfl
  intro i hi
  simp only [windowWeight,if_pos hi]

theorem localized_deficit (C : Clock) (h0 : C.H 0=0) (a : ℕ→ℝ) (ha : UnitSeq a)
    {t d σ e : ℝ} (ht : 0<t) (hd : 0≤d) (hσ : 0≤σ) (he : 0≤e)
    {N0 n N : ℕ} (hn : N0≤n)
    (hglobal : ∀ i≥N0, ordinary C a i≤d+σ)
    (hblock : ∀ i∈Finset.Ico n N, ordinary C a i≤d-e) :
    Delta C a t+e*(∑ i∈Finset.Ico n N,gammaWeight C t i)≤
      (d+σ)*Delta C oneSeq t+t*(∑ i∈range N0,C.H i) := by
  let v := fun i => gammaWeight C t i*ordinary C a i + e*windowWeight C t n N i
  have hvs : HasSum v (Delta C a t+e*(∑ i∈Finset.Ico n N,gammaWeight C t i)) :=
    (abel_hasSum C h0 a ha t ht).add ((window_hasSum C t n N).mul_left e)
  have hp : (∑ i∈range N0,v i)≤t*(∑ i∈range N0,C.H i) := by
    have hh : (∑ i∈range N0,v i)=(∑ i∈range N0,gammaWeight C t i*ordinary C a i) := by
      apply sum_congr rfl
      intro i hi
      have hi' : i∉Finset.Ico n N := by
        rw [Finset.mem_range] at hi
        rw [Finset.mem_Ico]
        omega
      simp only [v,windowWeight,if_neg hi',mul_zero,add_zero]
    rw [hh]
    exact gamma_head_bound C a ha t ht N0
  have htail : ∀ i≥N0, v i≤(d+σ)*gammaWeight C t i := by
    intro i hi
    have hg := gamma_nonneg C t ht.le i
    by_cases hw : i∈Finset.Ico n N
    · simp only [v,windowWeight,if_pos hw]
      have h := hblock i hw
      nlinarith [mul_le_mul_of_nonneg_right h hg,mul_nonneg hσ hg]
    · simp only [v,windowWeight,if_neg hw,mul_zero,add_zero]
      nlinarith [mul_le_mul_of_nonneg_right (hglobal i hi) hg]
  have hb := gamma_hasSum C h0 t ht
  have hh := sum_compare_tail hvs.summable hb.summable
    (fun i => gamma_nonneg C t ht.le i) (show 0≤d+σ by positivity) hp htail
  rwa [hvs.tsum_eq,hb.tsum_eq] at hh

theorem first_crossing (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a)
    {n : ℕ} (hn : 0<n) {d e : ℝ} (he : 0<e) (hbad : ordinary C a n≤d-e) :
    ∃ N : ℕ, n<N ∧ (1+e/2)*C.H n < C.H N ∧
        ∀ i∈Finset.Ico n N, ordinary C a i≤d-e/2 := by
  have hzero := clock_pos_ne_zero C hn
  have hex : ∃ N, (1+e/2)*C.H n<C.H N :=
    (C.top.eventually (eventually_gt_atTop ((1+e/2)*C.H n))).exists
  let N := Nat.find hex
  have hN := Nat.find_spec hex
  have hnN : n<N := by
    by_contra! h
    have hh := C.mono.monotone h
    change (1+e/2)*C.H n<C.H N at hN
    nlinarith
  refine ⟨N,hnN,hN,fun i hi => ?_⟩
  rw [Finset.mem_Ico] at hi
  have hbelow : C.H i≤(1+e/2)*C.H n := not_lt.mp (Nat.find_min hex hi.2)
  have hi0 := clock_pos_ne_zero C (hn.trans_le hi.1)
  have hmono := C.mono.monotone hi.1
  have hratio : 1-C.H n/C.H i≤e/2 := by
    rw [← div_self hi0.ne',← sub_div]
    apply (div_le_iff₀ hi0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hmono (show 0≤e/2 by positivity)]
  have hLip := abs_le.mp ((ordinary_lipschitz C a ha hn hi.1).trans hratio)
  linarith [hLip.2]

theorem window_lower_bound (C : Clock) {t l u e : ℝ} (ht : 0<t) (hl : 0<l) (he : 0<e)
    {n N : ℕ} (hn : n≤N)
    (hl' : l≤t*C.H n) (hu' : t*C.H n≤u) (hcross : (1+e/2)*C.H n<C.H N) :
    l*exp (-u)*(1-exp (-(e*l/2))) ≤ ∑ i∈Finset.Ico n N,gammaWeight C t i := by
  have hm : t*C.H n*(∑ i∈Finset.Ico n N,mass C t i)≤∑ i∈Finset.Ico n N,gammaWeight C t i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (C.mono.monotone (Finset.mem_Ico.mp hi).1) ht.le)
      (mass_nonneg C t ht.le i)
  rw [mass_Ico C t hn] at hm
  have hδ : e*l/2≤t*C.H N-t*C.H n := by
    have h1 := mul_lt_mul_of_pos_left hcross ht
    have h2 := mul_le_mul_of_nonneg_left hl' (show 0≤e/2 by positivity)
    nlinarith
  have hS : survival C t N≤survival C t n*exp (-(e*l/2)) := by
    unfold survival
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have hbase : exp (-u)≤survival C t n := by
    unfold survival; exact exp_le_exp.mpr (by linarith)
  have hpos : 0≤1-exp (-(e*l/2)) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hlow : exp (-u)*(1-exp (-(e*l/2)))≤survival C t n-survival C t N := by
    nlinarith [mul_le_mul_of_nonneg_right hbase hpos]
  calc
    _ = l*(exp (-u)*(1-exp (-(e*l/2)))) := by ring
    _ ≤ t*C.H n*(exp (-u)*(1-exp (-(e*l/2)))) :=
      mul_le_mul_of_nonneg_right hl' (mul_nonneg (exp_pos _).le hpos)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hlow (mul_nonneg ht.le (C.nonneg n))).trans hm

/-- Equality of endpoints forces a plateau on every compact clock window. -/
theorem plateau_necessary (C : Clock) (h0 : C.H 0=0) (a : ℕ→ℝ) (ha : UnitSeq a)
    {d : ℝ} (hd : 0≤d) (huo : Upper atTop (ordinary C a) d)
    (heq : limsup (Delta C a) posZero=d) : Plateau C a d := by
  intro l hl u hul e he M hM
  let g := l*exp (-u)*(1-exp (-(e*l/2)))
  have hg : 0<g := by
    unfold g
    apply mul_pos (mul_pos hl (exp_pos _))
    apply sub_pos.mpr (exp_lt_one_iff.mpr _)
    have hh : 0<e*l/2 := by positivity
    linarith
  let loss := (e/2)*g
  have hLoss : 0<loss := by positivity
  let σ := min (e/2) (loss/4)
  have hσ : 0<σ := lt_min (by positivity) (by positivity)
  have hσ1 : σ≤e/2 := min_le_left _ _
  have hσ2 : σ≤loss/4 := min_le_right _ _
  obtain ⟨N0,hN0⟩ := eventually_atTop.mp (huo σ hσ)
  have hMsmall : ∀ᶠ t in posZero, t*M<1 := by
    simpa [mul_comm] using (constant_mul_zero M).eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1))
  have hHsmall : ∀ᶠ t in posZero, t*C.H N0<l := by
    simpa [mul_comm] using (constant_mul_zero (C.H N0)).eventually (Iio_mem_nhds hl)
  have hsmall : ∀ᶠ t in posZero, t*(∑ i∈range N0,C.H i)<loss/4 := by
    simpa [mul_comm] using (constant_mul_zero (∑ i∈range N0,C.H i)).eventually
      (Iio_mem_nhds (show (0:ℝ)<loss/4 by positivity))
  have hfreq : ∃ᶠ t in posZero, d-loss/4<Delta C a t := by
    apply frequently_lt_of_lt_limsup
      (isCoboundedUnder_le_of_eventually_le posZero (pos_eventually.mono fun t ht => (Delta_bounds C a ha t ht).1))
    rw [heq]; linarith
  obtain ⟨t,htd,ht,htM,htH,hts⟩ :=
    (hfreq.and_eventually (pos_eventually.and (hMsmall.and (hHsmall.and hsmall)))).exists
  let y := 1/t
  have hy : M<y := (lt_div_iff₀ ht).mpr (by simpa [mul_comm] using htM)
  refine ⟨y,hy,fun n hnl hnu => ?_⟩
  have hyt : t*y=1 := by dsimp [y]; field_simp
  have hnl' : l≤t*C.H n := by
    nlinarith [mul_le_mul_of_nonneg_left hnl ht.le, congrArg (fun z => z*l) hyt]
  have hnu' : t*C.H n≤u := by
    nlinarith [mul_le_mul_of_nonneg_left hnu ht.le, congrArg (fun z => z*u) hyt]
  have hn0 : N0≤n := by
    by_contra! hh
    have hmono := C.mono.monotone hh.le
    linarith [mul_le_mul_of_nonneg_left hmono ht.le]
  have hn : 0<n := by
    by_contra! hn
    have hz : n=0 := by omega
    rw [hz,h0,mul_zero] at hnl'
    linarith
  by_contra! hbad
  have hD : ordinary C a n≤d-e := by
    by_contra! hh
    have hp := hN0 n hn0
    have hnorm : |ordinary C a n-d|≤e := by rw [abs_le]; constructor <;> linarith
    linarith
  obtain ⟨N,hnN,hcross,hblock⟩ := first_crossing C a ha hn he hD
  have hwindow := window_lower_bound C ht hl he hnN.le hnl' hnu' hcross
  change g≤_ at hwindow
  have hdef := localized_deficit C h0 a ha ht hd hσ.le (show 0≤e/2 by positivity) (N:=N) hn0 hN0 hblock
  have hx : loss≤(e/2)*(∑ i∈Finset.Ico n N,gammaWeight C t i) :=
    mul_le_mul_of_nonneg_left hwindow (by positivity)
  have hB := Delta_bounds C oneSeq oneUnit t ht
  nlinarith [mul_le_of_le_one_right (show 0≤d+σ by positivity) hB.2]

theorem upper_plateau_iff (C : Clock) (h0 : C.H 0=0) (hf : FineClock C) (a : ℕ→ℝ) (ha : UnitSeq a) :
    limsup (Delta C a) posZero=limsup (ordinary C a) atTop ↔
      Plateau C a (limsup (ordinary C a) atTop) := by
  have hb := ordinary_lim_bounds C a ha
  have hd : limsup (ordinary C a) atTop∈Icc (0:ℝ) 1 :=
    ⟨hb.1.trans hb.2.1,hb.2.2⟩
  constructor
  · exact plateau_necessary C h0 a ha hd.1 (upper_ordinary C a ha)
  · intro hp
    exact le_antisymm (ordinary_analytic_upper_le C h0 a ha) (plateau_suffices C h0 hf a ha hd hp)

end
end Density

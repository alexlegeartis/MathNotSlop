import Similarity

open Filter Set Finset Real
open scoped Topology
namespace Density

noncomputable section

def cum (C : Clock) (a : ℕ→ℝ) (n : ℕ) := ∑ i∈range n, step C i*a i
def ordinary (C : Clock) (a : ℕ→ℝ) (n : ℕ) := cum C a n/C.H n
def gammaWeight (C : Clock) (t : ℝ) (n : ℕ) := t*C.H n*mass C t n

theorem cum_succ (C : Clock) (a : ℕ→ℝ) (n : ℕ) :
    cum C a (n+1)=cum C a n+step C n*a n := by simp [cum,sum_range_succ]

theorem sum_step (C : Clock) (n : ℕ) : (∑ i∈range n,step C i)=C.H n-C.H 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,step]; ring

theorem cum_nonneg (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) (n : ℕ) : 0≤cum C a n :=
  sum_nonneg fun i _ => mul_nonneg (step_pos C i).le (ha i).1

theorem cum_le (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) (n : ℕ) : cum C a n≤C.H n-C.H 0 := by
  rw [← sum_step]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (step_pos C i).le (ha i).2

theorem clock_pos_ne_zero (C : Clock) {n : ℕ} (hn : 0<n) : 0<C.H n :=
  (C.nonneg 0).trans_lt (C.mono hn)

theorem ordinary_bounds (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) (n : ℕ) :
    0≤ordinary C a n ∧ ordinary C a n≤1 := by
  refine ⟨div_nonneg (cum_nonneg C a ha n) (C.nonneg n),?_⟩
  rcases eq_or_ne (C.H n) 0 with h|h
  · simp [ordinary,h]
  · have hh : 0<C.H n := lt_of_le_of_ne (C.nonneg n) h.symm
    apply (div_le_iff₀ hh).mpr
    linarith [cum_le C a ha n,C.nonneg 0]

theorem cum_diff (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) {n m : ℕ} (hnm : n≤m) :
    0≤cum C a m-cum C a n ∧ cum C a m-cum C a n≤C.H m-C.H n := by
  have he : (∑ i∈Ico n m,step C i*a i) = cum C a m-cum C a n := sum_Ico_eq_sub _ hnm
  have he' : (∑ i∈Ico n m,step C i)=C.H m-C.H n := by
    rw [sum_Ico_eq_sub _ hnm,sum_step,sum_step]; ring
  rw [← he,← he']
  exact ⟨sum_nonneg (fun i _ => mul_nonneg (step_pos C i).le (ha i).1),
    sum_le_sum (fun i _ => mul_le_of_le_one_right (step_pos C i).le (ha i).2)⟩

theorem ordinary_lipschitz (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) {n m : ℕ}
    (hn : 0<n) (hnm : n≤m) :
    |ordinary C a m-ordinary C a n|≤1-C.H n/C.H m := by
  have hN := clock_pos_ne_zero C hn
  have hM := clock_pos_ne_zero C (hn.trans_le hnm)
  let p := C.H n/C.H m
  let v := (cum C a m-cum C a n)/C.H m
  have hp0 : 0≤p := div_nonneg hN.le hM.le
  have hp1 : p≤1 := (div_le_one hM).mpr (C.mono.monotone hnm)
  have hv0 : 0≤v := div_nonneg (cum_diff C a ha hnm).1 hM.le
  have hv1 : v≤1-p := by
    dsimp [v,p]
    rw [← div_self hM.ne',← sub_div]
    exact div_le_div_of_nonneg_right (cum_diff C a ha hnm).2 hM.le
  have he : ordinary C a m=p*ordinary C a n+v := by
    unfold ordinary p v
    field_simp [hN.ne',hM.ne']
    <;> ring
  have hb := ordinary_bounds C a ha n
  change |ordinary C a m-ordinary C a n|≤1-p
  rw [he,abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.mpr hp1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp1) hb.1]

theorem ordinary_one (C : Clock) (h0 : C.H 0=0) {n : ℕ} (hn : 0<n) :
    ordinary C oneSeq n=1 := by
  unfold ordinary cum
  simp only [oneSeq,mul_one,sum_step,h0,sub_zero]
  exact div_self (clock_pos_ne_zero C hn).ne'

theorem ordinary_compl (C : Clock) (h0 : C.H 0=0) (a : ℕ→ℝ) {n : ℕ} (hn : 0<n) :
    ordinary C a n+ordinary C (compl a) n=1 := by
  rw [← ordinary_one C h0 hn]
  unfold ordinary cum
  rw [← add_div,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold compl oneSeq
  ring

theorem gamma_nonneg (C : Clock) (t : ℝ) (ht : 0≤t) (n : ℕ) : 0≤gammaWeight C t n :=
  mul_nonneg (mul_nonneg ht (C.nonneg n)) (mass_nonneg C t ht n)

theorem gamma_times_ordinary (C : Clock) (h0 : C.H 0=0) (a : ℕ→ℝ) (t : ℝ) (n : ℕ) :
    gammaWeight C t n*ordinary C a n = t*cum C a n*mass C t n := by
  rcases Nat.eq_zero_or_pos n with hz|hp
  · subst n; simp [gammaWeight,ordinary,cum,h0]
  · unfold gammaWeight ordinary
    field_simp [(clock_pos_ne_zero C hp).ne']
    <;> ring

/-- Finite Abel identity, with the exact terminal term. -/
theorem abel_prefix (C : Clock) (h0 : C.H 0=0) (a : ℕ→ℝ) (t : ℝ) (N : ℕ) :
    (∑ i∈range N,rateWeight C t i*a i) =
      (∑ i∈range N,gammaWeight C t i*ordinary C a i)+t*cum C a N*survival C t N := by
  induction N with
  | zero => simp [cum]
  | succ N ih =>
    rw [sum_range_succ,sum_range_succ,ih,gamma_times_ordinary C h0,cum_succ,rateWeight,mass]
    ring

theorem boundary_vanish (C : Clock) (h0 : C.H 0=0) (a : ℕ→ℝ) (ha : UnitSeq a)
    (t : ℝ) (ht : 0<t) :
    Tendsto (fun n => t*cum C a n*survival C t n) atTop (𝓝 0) := by
  have htop := C.top.const_mul_atTop ht
  have hlim : Tendsto (fun n => t*C.H n*survival C t n) atTop (𝓝 0) := by
    have hh := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp htop
    simpa [Function.comp_def,survival,neg_mul] using hh
  apply squeeze_zero (fun n => by positivity [cum_nonneg C a ha n, survival_pos C t n]) (fun n => ?_) hlim
  have hh : cum C a n≤C.H n := by simpa [h0] using cum_le C a ha n
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh ht.le) (survival_pos C t n).le

theorem abel_hasSum (C : Clock) (h0 : C.H 0=0) (a : ℕ→ℝ) (ha : UnitSeq a)
    (t : ℝ) (ht : 0<t) :
    HasSum (fun n => gammaWeight C t n*ordinary C a n) (Delta C a t) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => mul_nonneg
    (gamma_nonneg C t ht.le n) (ordinary_bounds C a ha n).1) _).mpr
  have hh : Tendsto (fun N => ∑ i∈range N,rateWeight C t i*a i) atTop (𝓝 (Delta C a t)) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun i => mul_nonneg (rateWeight_nonneg C t ht.le i) (ha i).1) _).mp
      (weighted_rate_summable C a ha t ht).hasSum
  have hl := hh.sub (boundary_vanish C h0 a ha t ht)
  rw [sub_zero] at hl
  apply hl.congr
  intro N
  rw [abel_prefix C h0 a t N]
  ring

theorem gamma_hasSum (C : Clock) (h0 : C.H 0=0) (t : ℝ) (ht : 0<t) :
    HasSum (gammaWeight C t) (Delta C oneSeq t) := by
  convert abel_hasSum C h0 oneSeq oneUnit t ht using 1
  funext n
  symm
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n; simp [gammaWeight,h0]
  · rw [ordinary_one C h0 h,mul_one]

theorem gamma_le_small (C : Clock) {t m : ℝ} (ht : 0≤t) {n : ℕ}
    (hm : t*C.H n≤m) : gammaWeight C t n≤m*mass C t n :=
  mul_le_mul_of_nonneg_right hm (mass_nonneg C t ht n)

theorem mass_Ico (C : Clock) (t : ℝ) {n N : ℕ} (hn : n≤N) :
    (∑ i∈Ico n N,mass C t i)=survival C t n-survival C t N := by
  rw [sum_Ico_eq_sub _ hn,sum_mass,sum_mass]
  ring

/-- A useful tail bound without choosing a cutoff index. -/
theorem exp_large_bound {u v b : ℝ} (hu : 0≤u) (huv : u≤v) (hb : b≤u) :
    u*(exp (-u)-exp (-v)) ≤
      8*exp (-b/4)*(exp (-u/4)-exp (-v/4)) := by
  let A := exp (-u/4)
  let B := exp (-v/4)
  have hA : 0<A := exp_pos _
  have hB : 0<B := exp_pos _
  have hBA : B≤A := exp_le_exp.mpr (by linarith)
  have hAb : A≤exp (-b/4) := exp_le_exp.mpr (by linarith)
  have hAu : A^2=exp (-u/2) := by
    unfold A
    rw [pow_two,← exp_add]
    congr 1; ring
  have hAc : u*A^2≤2 := by
    rw [hAu,show -u/2 = -(u/2) by ring,exp_neg]
    have h := Real.add_one_le_exp (u/2)
    have h' : u≤2*exp (u/2) := by linarith
    have he := (div_le_iff₀ (exp_pos (u/2))).mpr (show u≤2*exp (u/2) from h')
    simpa [div_eq_mul_inv] using he
  have hA4 : A^4=exp (-u) := by
    unfold A
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hB4 : B^4=exp (-v) := by
    unfold B
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hs : A^3+A^2*B+A*B^2+B^3≤4*A^3 := by
    have hb2 := pow_le_pow_left₀ hB.le hBA 2
    have hb3 := pow_le_pow_left₀ hB.le hBA 3
    nlinarith [mul_le_mul_of_nonneg_left hBA (sq_nonneg A),mul_le_mul_of_nonneg_left hb2 hA.le]
  have hfac : A^4-B^4=(A-B)*(A^3+A^2*B+A*B^2+B^3) := by ring
  rw [← hA4,← hB4,hfac]
  change u*((A-B)*(A^3+A^2*B+A*B^2+B^3))≤8*exp (-b/4)*(A-B)
  calc
    _ ≤ u*((A-B)*(4*A^3)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hBA)) hu
    _ = (u*A^2)*(4*A*(A-B)) := by ring
    _ ≤ 2*(4*A*(A-B)) := mul_le_mul_of_nonneg_right hAc (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hAb (sub_nonneg.mpr hBA)]

theorem gamma_le_large (C : Clock) {t b : ℝ} (ht : 0≤t) {n : ℕ}
    (hb : b≤t*C.H n) :
    gammaWeight C t n≤8*exp (-b/4)*mass C (t/4) n := by
  have hh := exp_large_bound (mul_nonneg ht (C.nonneg n))
    (mul_le_mul_of_nonneg_left (C.mono.monotone (Nat.le_succ n)) ht) hb
  unfold gammaWeight mass survival
  convert hh using 2 <;> (ring_nf <;> simp [Nat.succ_eq_add_one,Nat.add_comm])

end
end Density

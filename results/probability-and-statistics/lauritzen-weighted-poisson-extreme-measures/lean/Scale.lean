import Effective
import Tail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Filter Finset
open scoped BigOperators Topology
namespace Lauritzen

lemma sigma_lower {q:ℝ} (hq:0≤q) {h n:ℕ} (hh:h≤effective q n/2) :
    ((effective q n:ℕ):ℝ)*Real.sqrt (effective q n:ℝ)/4 ≤ sigma q h n := by
  have H := effective_lower hq hh
  have hs : 0≤sigma q h n := Real.sqrt_nonneg _
  have he := sigma_sq hq h n
  have hm : 0≤(effective q n:ℝ) := by positivity
  have hsq := Real.sq_sqrt hm
  have hu : 0≤((effective q n:ℕ):ℝ)*Real.sqrt (effective q n:ℝ)/4 := by positivity
  have H' : (((effective q n:ℕ):ℝ)*Real.sqrt (effective q n:ℝ)/4)^2 ≤ sigma q h n^2 := by
    rw [he]; rw [div_pow,mul_pow,hsq]; nlinarith
  exact le_of_not_gt (fun hn=> (not_lt_of_ge H') (pow_lt_pow_left₀ hn hs (by decide : 2≠0)))
lemma sigma_upper_small {q:ℝ} (hq:0≤q) (hq1:q≤1) {h n:ℕ} (hm:0<effective q n) :
    sigma q h n≤12*(effective q n:ℝ)^2 := by
  have H:=(smallq_upper hq hq1 (h:=h) hm).1
  have hm':(1:ℝ)≤(effective q n:ℝ):=by exact_mod_cast hm
  have hs:0≤sigma q h n:=Real.sqrt_nonneg _
  have he:=sigma_sq hq h n
  have H' : sigma q h n^2≤(12*(effective q n:ℝ)^2)^2:=by
    rw [he]; nlinarith [mul_le_mul_of_nonneg_right hm' (show 0≤(effective q n:ℝ)^3 by positivity)]
  exact le_of_not_gt (fun hn=>(not_lt_of_ge H') (pow_lt_pow_left₀ hn (by positivity) (by decide : 2≠0)))
lemma sigma_upper_large {q:ℝ} (hq:1≤q) {h n:ℕ} (hn:2≤n) :
    sigma q h n≤(n:ℝ)^2*q^(n-1) := by
  have hq0:0≤q:=by linarith
  have H : moment 2 q h n≤(n:ℝ)^3*q^n := by
    unfold moment
    calc
      _≤∑ _i∈Ico h n,(n:ℝ)^2*q^n:=by
        apply sum_le_sum; intro i hi
        have hi' : i+1≤n:=(mem_Ico.mp hi).2
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hi') _)
          (pow_le_pow_right₀ hq hi') (by positivity) (by positivity)
      _≤(n:ℝ)*((n:ℝ)^2*q^n):=by
        simp only [sum_const,nsmul_eq_mul,Nat.card_Ico]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n h) (by positivity)
      _=_:=by ring
  have hn' : (1:ℝ)≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have Hp : q^n≤(q^(n-1))^2:=by rw [←pow_mul]; exact pow_le_pow_right₀ hq (by omega)
  have H' : sigma q h n^2≤((n:ℝ)^2*q^(n-1))^2:=by
    rw [sigma_sq hq0,mul_pow,←pow_mul]
    exact H.trans ((mul_le_mul_of_nonneg_left Hp (by positivity)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn' (by norm_num : 3≤2*2)) (by positivity)))
  exact le_of_not_gt (fun hn'=>(not_lt_of_ge H') (pow_lt_pow_left₀ hn' (by positivity) (by decide : 2≠0)))

-- Common bounds valid for both q regimes, with one effective block m.
lemma scaled_third_bound {q:ℝ} (hq:0<q) {h n:ℕ} (hh:h≤effective q n/2)
    (hm:0<effective q n) (hn:h<n) :
    moment 3 q h n/(sigma q h n)^3 ≤ 98304/(Real.sqrt (effective q n:ℝ)) := by
  let m:=effective q n
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hs:=sigma_pos hq hn
  have hr:=Real.sqrt_pos.mpr hmR
  have hsq:=Real.sq_sqrt hmR.le
  have hlo:=sigma_lower hq.le hh
  change (m:ℝ)*Real.sqrt (m:ℝ)/4 ≤ sigma q h n at hlo
  have hp:0<(m:ℝ)*Real.sqrt (m:ℝ)/4 := by positivity
  have denle := pow_le_pow_left₀ hp.le hlo 3
  change moment 3 q h n/(sigma q h n)^3≤98304/Real.sqrt (m:ℝ)
  by_cases hq1:q≤1
  · have H := (smallq_upper hq.le hq1 (h:=h) hm).2
    change moment 3 q h n≤1536*(m:ℝ)^4 at H
    calc
      _ ≤ moment 3 q h n/(((m:ℝ)*Real.sqrt (m:ℝ)/4)^3) := div_le_div_of_nonneg_left (moment_nonneg 3 hq.le _ _) (by positivity) denle
      _ ≤ 1536*(m:ℝ)^4/(((m:ℝ)*Real.sqrt (m:ℝ)/4)^3) := div_le_div_of_nonneg_right H (by positivity)
      _ = _ := by field_simp [hmR.ne',hr.ne']; nlinarith [congrArg (fun x:ℝ=>98304*(m:ℝ)^3*x) hsq]
  · have Hm : m=n := effective_eq (by linarith) n
    have H := third_le_n_var hq.le h n
    rw [←sigma_sq hq.le h n] at H
    calc
      _≤((n:ℝ)*sigma q h n^2)/sigma q h n^3:=div_le_div_of_nonneg_right H (by positivity)
      _=(n:ℝ)/sigma q h n:=by field_simp [hs.ne']
      _≤(n:ℝ)/((m:ℝ)*Real.sqrt (m:ℝ)/4):=div_le_div_of_nonneg_left (by positivity) hp hlo
      _=4/Real.sqrt (m:ℝ):=by rw [←Hm]; field_simp [hmR.ne',hr.ne']
      _≤_:=div_le_div_of_nonneg_right (by norm_num) hr.le

lemma tendsto_sqrt_nat {m:ℕ→ℕ} (hm:Tendsto m atTop atTop) : Tendsto (fun i=>Real.sqrt (m i:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
lemma scale_limits {q:ℕ→ℝ} {n:ℕ→ℕ} (h:ℕ) (hq:∀ᶠ i in atTop,0<q i)
    (hn:Tendsto n atTop atTop) (hm:Tendsto (fun i=>moment 1 (q i) 0 (n i)) atTop atTop) :
    Tendsto (fun i=>effective (q i) (n i)) atTop atTop ∧
    Tendsto (fun i=>sigma (q i) h (n i)) atTop atTop ∧
    Tendsto (fun i=>sigma (q i) h (n i)/(effective (q i) (n i):ℝ)) atTop atTop ∧
    Tendsto (fun i=>moment 3 (q i) h (n i)/(sigma (q i) h (n i))^3) atTop (𝓝 0) := by
  let m := fun i=>effective (q i) (n i)
  have hm' : Tendsto m atTop atTop := effective_tendsto (hq.mono fun _ H=>H.le) hn hm
  have hroot:=tendsto_sqrt_nat hm'
  have hbig : Tendsto (fun i=>Real.sqrt (m i:ℝ)/4) atTop atTop := Tendsto.atTop_div_const (by norm_num) hroot
  have HH : ∀ᶠ i in atTop,h≤m i/2 ∧ 0<m i ∧ h<n i := by
    filter_upwards [(tendsto_atTop.1 hm') (2*h+1),(tendsto_atTop.1 hn) (h+1)] with i hi hn'
    exact ⟨by omega,by omega,by omega⟩
  refine ⟨hm',?_,?_,?_⟩
  · apply tendsto_atTop_mono' atTop ?_ hbig
    filter_upwards [hq,HH] with i hqi hi
    have H:=sigma_lower hqi.le hi.1
    have hmi:(1:ℝ)≤(m i:ℝ):=by exact_mod_cast hi.2.1
    have He : Real.sqrt (m i:ℝ)/4≤(m i:ℝ)*Real.sqrt (m i:ℝ)/4 := by
      have H := mul_le_mul_of_nonneg_right hmi (Real.sqrt_nonneg (m i:ℝ))
      linarith
    exact He.trans H
  · apply tendsto_atTop_mono' atTop ?_ hbig
    filter_upwards [hq,HH] with i hqi hi
    have H:=sigma_lower hqi.le hi.1
    have hmi:0<(m i:ℝ):=by exact_mod_cast hi.2.1
    exact (le_div_iff₀ hmi).mpr (by nlinarith)
  · have ht := (tendsto_inv_atTop_zero.comp hroot).const_mul (98304:ℝ)
    simp only [mul_zero] at ht
    have ht' : Tendsto (fun i=>98304/Real.sqrt (m i:ℝ)) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using ht
    apply squeeze_zero' ?_ ?_ ht'
    · filter_upwards [hq] with i hqi; exact div_nonneg (moment_nonneg 3 hqi.le _ _) (by unfold sigma; positivity)
    · filter_upwards [hq,HH] with i hqi hi
      exact scaled_third_bound hqi hi.1 hi.2.1 hi.2.2

end Lauritzen

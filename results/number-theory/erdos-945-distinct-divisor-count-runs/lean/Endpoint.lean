import PartitionRate
import PoolRate
open Finset Filter Asymptotics
open scoped BigOperators Topology
namespace Erdos945
set_option maxHeartbeats 600000

theorem eventual_log_budget (pnt : PrimeNumberInputs) (hr : HardyRamanujanInput)
    (A : ℝ) (hA : 3/Real.pi^2 < A) :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ,
      Real.log (n+k:ℕ) ≤ A*(k:ℝ)*Real.log k^3*Real.log (Real.log k) ∧
        Set.InjOn (fun i => (n+i).divisors.card) (Icc 1 k : Finset ℕ) := by
  let base : ℝ := 3/(2*Real.pi^2)
  have hb : 0<base := by dsimp only [base]; positivity
  have hbbb : 2*base = 3/Real.pi^2 := by dsimp only [base]; ring
  obtain ⟨C,hbC,hCA⟩ := exists_between (show base < A/2 by linarith)
  obtain ⟨B,hbB,hBC⟩ := exists_between hbC
  have hB := hb.trans hbB
  have hC := hb.trans hbC
  obtain ⟨R,hR,hRA⟩ := exists_between (show 1 < A/(2*C) from
    (lt_div_iff₀ (by positivity)).2 (by linarith))
  obtain ⟨g,hg,hgR⟩ := exists_between hR
  have hbudget : 0 < A-2*C*R := by
    have := (lt_div_iff₀ (show 0<2*C by positivity)).1 hRA
    nlinarith
  have hB' : 3 < B*(2*Real.pi^2) := (div_lt_iff₀ (by positivity)).1 hbB
  obtain ⟨J,hJ,hJB⟩ := exists_between (show 2<(2*Real.pi)^2*B/3 by
    apply (lt_div_iff₀ (by norm_num)).2
    nlinarith)
  have hJs : 0 ≤ 3*J/B := by positivity
  have hj : Real.sqrt (3*J/B)<2*Real.pi := (Real.sqrt_lt' (by positivity)).2 (by
    apply (div_lt_iff₀ hB).2
    simpa only [mul_comm (3:ℝ) J] using (lt_div_iff₀ (by norm_num : (0:ℝ)<3)).1 hJB)
  obtain ⟨q,hq₁,hq₂⟩ := exists_between hj
  have hq : 0<q := (Real.sqrt_nonneg _).trans_lt hq₁
  have hSbudget : 3*J ≤ q^2*B := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq₁.le 2
    rw [Real.sq_sqrt hJs] at h
    exact (div_le_iff₀ hB).1 h
  have hSEnough := partSize_enough hr B C J q hB hBC hJ hq hq₂ hSbudget
  have hs := partSize_bounds B C hB hBC
  have hLn := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs3 : ∀ᶠ k : ℕ in atTop, (partSize B k:ℝ) ≤ C*Real.log k^3 := by
    filter_upwards [hs,hLn.eventually_ge_atTop 1] with k hbnd hlog
    refine hbnd.2.trans ?_
    have hlog' : 0 ≤ Real.log (k:ℝ) := zero_le_one.trans hlog
    unfold polylog
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.log_le_self hlog') (by positivity)) hC.le
  have hU := cutoff_count pnt g R C hg hgR hC (partSize B) hs3
  have hcut := cutoff_upper g R (zero_lt_one.trans hg) hgR
  have hk16 : Tendsto (fun k : ℕ => 16*k) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    omega
  have hP16 := hk16.eventually (pnt_eventually pnt)
  have hlarge := (polylog_atTop.const_mul_atTop hbudget).eventually_ge_atTop 171
  filter_upwards [hSEnough,hs,hU,hcut,pnt_eventually pnt,hP16,hlarge,
    hLn.eventually_ge_atTop 1,(Real.tendsto_log_atTop.comp hLn).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with k hDE hS hU hcut hPk hp16 hlarge hL hLL hk0
  let S := partSize B k
  let U := cutoff g k
  obtain ⟨hu₀,hu₁,hu₂⟩ := hU
  have hk : 0 < k := hk0
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  obtain ⟨pool,hpool,hcard⟩ := primePool k U S hk hu₀ hu₁ hu₂
  obtain ⟨n,hn,hinj⟩ := block_with_log_budget k S U hk hu₀ _ hDE
    (fun l hl => (mem_primeDict.1 hl).2) (fun l hl => (mem_primeDict.1 hl).1) pool hpool hcard
  refine ⟨n,hn.trans ?_,hinj⟩
  let L := Real.log k
  change 1 ≤ L at hL
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hLL₀ : 0 ≤ Real.log L := zero_le_one.trans hLL
  have hlogk : Real.log (k:ℝ) ≤ k := Real.log_le_self hkR.le
  have hlog101 : Real.log (101:ℝ) ≤ 101 := Real.log_le_self (by norm_num)
  have hK1 : (1:ℝ) ≤ k := by exact_mod_cast hk0
  have htheta : theta (16*k) ≤ 32*(k:ℝ) := by
    have hh := hp16.2.2
    push_cast at hh
    linarith
  have hπ : piCount k*Real.log k ≤ 2*(k:ℝ) := hPk.2.1
  have hsmall : Real.log 101+2*Real.log k+2*(piCount k*Real.log k+theta (16*k)) ≤ 171*(k:ℝ) := by
    linarith only [hlog101,hlogk,hK1,hπ,htheta]
  have hmain : (k:ℝ)*(S:ℝ)*Real.log U ≤ (C*R)*((k:ℝ)*L^3*Real.log L) := by
    have hSp : (S:ℝ) ≤ C*(L^2*Real.log L) := hS.2
    have hLU : Real.log U ≤ R*L := hcut
    calc
      _ ≤ ((k:ℝ)*(C*(L^2*Real.log L)))*(R*L) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hSp hkR.le) hLU
          (Real.log_nonneg (by exact_mod_cast hu₀)) (by positivity)
      _ = _ := by ring
  have hl : (A-2*C*R)*polylog k ≤ (A-2*C*R)*(L^3*Real.log L) := by
    apply mul_le_mul_of_nonneg_left _ hbudget.le
    change L^2*Real.log L ≤ L^3*Real.log L
    rw [show L^(3:ℕ) = L^2*L by ring]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (sq_nonneg L)) hLL₀
  have hgap := mul_le_mul_of_nonneg_left (hlarge.trans hl) hkR.le
  change Real.log 101 + 2*Real.log k + 2*(piCount k*Real.log k + theta (16*k) +
    (k:ℝ)*(S:ℝ)*Real.log U) ≤ A*(k:ℝ)*L^3*Real.log L
  nlinarith only [hsmall,hmain,hgap]

theorem erdos945_lower_bound (pnt : PrimeNumberInputs) (hr : HardyRamanujanInput)
    (c : ℝ) (hc : 0<c) (hcs : c < Real.pi^2/3) :
    ∀ᶠ x : ℝ in atTop, ∃ n k : ℕ, (n+k:ℕ) ≤ x ∧
      c * lengthScale (Real.log x) ≤ (k:ℝ) ∧
      Set.InjOn (fun i => (n+i).divisors.card) (Icc 1 k : Finset ℕ) := by
  have hπ : 0 < Real.pi^2 := by positivity
  have ha : 3/Real.pi^2 < 1/c := by
    apply (lt_div_iff₀ hc).2
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hπ).2
    have h := (lt_div_iff₀ (by norm_num : (0:ℝ)<3)).1 hcs
    linarith
  obtain ⟨A,hA,hAc⟩ := exists_between ha
  have hApos : 0<A := (by positivity : 0<3/Real.pi^2).trans hA
  have hh : c < 1/A := (lt_div_iff₀ hApos).2 (by
    have h := (lt_div_iff₀ hc).1 hAc
    simpa only [mul_comm] using h)
  obtain ⟨d,hcd,hd⟩ := exists_between hh
  exact invert_eventual_log_bound A d c hApos hc hcd ((lt_div_iff₀ hApos).1 hd)
    (eventual_log_budget pnt hr A hA)

#print axioms erdos945_lower_bound
end Erdos945

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Base
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import WalkFinal
import Density


/-! Consolidated from Rates.lean; unreplayed downstream module. -/
open Real Filter
namespace ER
theorem eps_choice {δ : ℝ} (hd : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ e < 1/8 ∧ (1/2+e)*(1/2+3*e) < 1/4+δ/2 := by
  let e := min (1/16 : ℝ) (δ/8)
  have he : 0 < e := by unfold e; positivity
  have h1 : e ≤ 1/16 := min_le_left _ _
  have h2 : e ≤ δ/8 := min_le_right _ _
  exact ⟨e,he,by linarith,by nlinarith⟩

noncomputable def cutoff (N e : ℝ) : ℕ := ⌈2*N^(1/2+e)⌉₊ + 1

theorem cutoff_bounds {N e : ℝ} (hn : 1 ≤ N) (he : 0 < e) :
    N^e * √(N+1) ≤ (cutoff N e : ℝ)-1 ∧
    (cutoff N e : ℝ) ≤ 4 * N^(1/2+e) := by
  have h : 0 < N := by linarith
  have h1 := Nat.le_ceil (2*N^(1/2+e))
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*N^(1/2+e))
  have h3 := Real.one_le_rpow hn (by positivity : (0:ℝ) ≤ 1/2+e)
  unfold cutoff
  push_cast
  constructor
  · have hs : √(N+1) ≤ 2 * √N := by
      have h4 := Real.sq_sqrt (show 0 ≤ N+1 by linarith)
      have h5 := Real.sq_sqrt h.le
      nlinarith [Real.sqrt_nonneg N,Real.sqrt_nonneg (N+1)]
    apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ N^e)).trans
    calc
      _ = 2*N^(1/2+e) := by rw [Real.sqrt_eq_rpow,Real.rpow_add h]; ring
      _ ≤ _ := by linarith only [h1]
  · linarith

theorem tail_eventually {e c : ℝ} (he : 0 < e) (hc : 0 < c) :
    ∀ᶠ N : ℝ in atTop, (2*N+1)*exp (-c*((cutoff N e : ℝ)-1)/√(N+1)) ≤ 3*N^(-2:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_atTop he).bound (show 0 < c/3 by positivity)] with N hn hlog
  have h : 0 < N := by linarith
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn),
    abs_of_nonneg (show 0 ≤ N^e by positivity)] at hlog
  have ha := (cutoff_bounds hn he).1
  have hb : -c*((cutoff N e : ℝ)-1)/√(N+1) ≤ log N * (-3) := by
    rw [div_le_iff₀ (by positivity : 0 < √(N+1))]
    have hl : 3*log N ≤ c*N^e := by linarith
    linarith [mul_le_mul_of_nonneg_right hl (sqrt_nonneg (N+1)),
      mul_le_mul_of_nonneg_left ha hc.le]
  calc
    _ ≤ (3*N)*exp (log N * (-3)) :=
      mul_le_mul (by linarith) (exp_le_exp.mpr hb) (exp_pos _).le (by positivity)
    _ = 3*N^(-2:ℝ) := by
      rw [← Real.rpow_def_of_pos h, mul_assoc]
      congr 1
      calc
        _ = N^(1:ℝ)*N^(-3:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add h]; norm_num

theorem dyadic_power {b : ℝ} (hb : b < 0) :
    Summable (fun j : ℕ => ((2:ℝ)^j)^b) := by
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ (2:ℝ)^b)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) hb)
  exact hg.congr fun j => by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),mul_comm,
      Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
end ER

/-! Consolidated from Dyadic.lean; unreplayed downstream module. -/
open MeasureTheory Filter
open scoped ENNReal
theorem dyadic_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (k : Ω → ℕ → ℝ) (hm : ∀ x, Monotone (k x)) {p : ℝ} (hp : 0 ≤ p)
    (hs : (∑' j : ℕ, μ {x | ((↑(2^j : ℕ) : ℝ)^p) ≤ k x (2^j)}) ≠ ∞) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, k x n ≤ (2:ℝ)^p * (n:ℝ)^p := by
  filter_upwards [ae_eventually_notMem hs] with x hx
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hx
  filter_upwards [eventually_ge_atTop (2^J : ℕ)] with n hn
  let j := Nat.log 2 n
  have hj : J ≤ j := Nat.le_log_of_pow_le (by decide) hn
  have hn' : n < 2^(j+1) := Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self j)
  have hb : 2^(j+1) ≤ 2*n := by
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (ne_of_gt (lt_of_lt_of_le (by positivity) hn)))
  have h : k x (2^(j+1)) < (↑(2^(j+1) : ℕ) : ℝ)^p := lt_of_not_ge (hJ _ (Nat.le_succ_of_le hj))
  rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)]
  exact ((hm x hn'.le).trans h.le).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hb) hp)

/-! Consolidated from RateBridge.lean; unreplayed downstream module. -/
open MeasureTheory Filter Real
open scoped ENNReal
namespace ER
noncomputable def Mtail (c : ℝ) (N H : ℕ) :=
  (2*(N:ℝ)+1)*exp (-c*((H:ℝ)-1)/√((N:ℝ)+1))
theorem rate_bridge (μ : Measure Path) [IsProbabilityMeasure μ] (k : Path → ℕ → ℕ)
    (hm : ∀ f, Monotone (k f))
    (est : ∀ e : ℝ, 0 < e → e < 1/8 → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ N H : ℕ, 0 < N → 0 < H →
      (∀ r : ℕ, 0 < r → μ.real {f | r ≤ k f N} ≤ Mtail c N H +
        C*(H:ℝ)^(1/2+3*e)/√(r:ℝ)) ∧
      (∫ f, (k f N:ℝ) ∂μ) ≤ (N:ℝ)*Mtail c N H + C*√(N:ℝ)*(H:ℝ)^(1/2+3*e))
    {δ : ℝ} (hd : 0 < δ) :
    (∀ᵐ f ∂μ, ∀ᶠ n : ℕ in atTop, (k f n:ℝ) ≤ (2:ℝ)^(1/2+δ)*(n:ℝ)^(1/2+δ)) ∧
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, (∫ f, (k f n:ℝ) ∂μ) ≤ K*(n:ℝ)^(3/4+δ) := by
  obtain ⟨e,he,he',hg⟩ := eps_choice hd
  obtain ⟨C,c,hC,hc,H⟩ := est e he he'
  let a := (1:ℝ)/2+e
  let b := (1:ℝ)/2+3*e
  let p := (1:ℝ)/2+δ
  let d := a*b-p*(1/2)
  have dn : d < 0 := by unfold d a b p; linarith
  have bp : 0 < b := by unfold b; positivity
  have common : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < cutoff n e ∧
      Mtail c n (cutoff n e) ≤ 3*(n:ℝ)^(-2:ℝ) ∧
      (cutoff n e:ℝ)^b ≤ (4:ℝ)^b*(n:ℝ)^(a*b) := by
    filter_upwards [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually (tail_eventually he hc)] with n hn hn'
    refine ⟨hn, Nat.succ_pos _,hn',?_⟩
    have hN : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
    apply (Real.rpow_le_rpow (by positivity) (cutoff_bounds hN he).2 bp.le).trans
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul (by positivity)]
  constructor
  · let A := fun n : ℕ => {f : Path | (n:ℝ)^p ≤ (k f n:ℝ)}
    have tail : ∀ᶠ n : ℕ in atTop, μ.real (A n) ≤ 3*(n:ℝ)^(-2:ℝ) +
        (C*4^b)*(n:ℝ)^d := by
      filter_upwards [common] with n h
      obtain ⟨hn,hh,ht,hb⟩ := h
      have np : 0 < (n:ℝ) := by exact_mod_cast hn
      let r := ⌈(n:ℝ)^p⌉₊
      have rp : 0 < r := Nat.ceil_pos.mpr (by positivity)
      have eq : A n = {f | r ≤ k f n} := by
        ext f
        change ((n:ℝ)^p ≤ (k f n:ℝ)) ↔ ⌈(n:ℝ)^p⌉₊ ≤ k f n
        exact Nat.ceil_le.symm
      rw [eq]
      apply ((H n _ hn hh).1 r rp).trans
      apply add_le_add ht
      have sl : (n:ℝ)^(p*(1/2)) ≤ √(r:ℝ) := by
        rw [Real.rpow_mul np.le,← sqrt_eq_rpow]
        exact sqrt_le_sqrt (Nat.le_ceil _)
      calc
        _ ≤ C*(4^b*(n:ℝ)^(a*b))/(n:ℝ)^(p*(1/2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hb hC.le) (by positivity) sl
        _ = _ := by unfold d; rw [Real.rpow_sub np]; ring
    have S : Summable (fun j : ℕ => μ.real (A (2^j))) := by
      apply Summable.of_norm_bounded_eventually_nat
        (((dyadic_power (by norm_num : (-2:ℝ)<0)).mul_left 3).add
          ((dyadic_power dn).mul_left (C*4^b)))
      filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually tail] with j hj
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      simpa using hj
    have E : (∑' j : ℕ, μ (A (2^j))) ≠ ∞ := by
      simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)] using S.tsum_ofReal_ne_top
    exact dyadic_bound (μ := μ) (fun f n => (k f n:ℝ))
      (fun f i j l => Nat.cast_le.mpr (hm f l)) (p := p) (by unfold p; positivity) E
  · refine ⟨3+C*4^b,?_⟩
    filter_upwards [common] with n h
    obtain ⟨hn,hh,ht,hb⟩ := h
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
    apply ((H n _ hn hh).2).trans
    rw [add_mul]
    apply add_le_add
    · apply (mul_le_mul_of_nonneg_left ht np.le).trans
      calc
        _ = 3*(n:ℝ)^(1+(-2:ℝ)) := by rw [Real.rpow_add np,Real.rpow_one]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1 (by linarith)) (by norm_num)
    · apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C*√(n:ℝ))).trans
      calc
        _ = C*4^b*(n:ℝ)^(1/2+a*b) := by rw [Real.rpow_add np,sqrt_eq_rpow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1
          (by unfold a b; linarith)) (by positivity)
end ER

/-! Consolidated from Result.lean; unreplayed downstream module. -/
open MeasureTheory Filter Topology Real
namespace ER

/-- All claims for the actual inclusive local-time process of SSRW.
The non-Mathlib inputs are the explicitly typed, established probability
laws/estimates cited in the crosswalk. No conclusion of the paper is a premise. -/
theorem favorite_time_density (D : RowInput) (T : TothInput D) (BH : HoeffdingInput)
    (S : StackInput) (R : ReturnInput) (F : ReflectInput) (I : InfTiesInput)
    (μ : Measure Path) [IsProbabilityMeasure μ] (hw : WalkLaw μ) :
    (∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop, (∫ f : Path, (kappa f n:ℝ) ∂μ) ≤ K*(n:ℝ)^(3/4+δ)) ∧
    (∀ᵐ f ∂μ, (∀ δ : ℝ, 0 < δ → rateAt f δ) ∧
      Tendsto (fun n => (kappa f n:ℝ)/(n:ℝ)) atTop (𝓝 0) ∧
      ∃ ν : ℕ → ℕ, StrictMono ν ∧ ν 0 = 0 ∧ (∀ j, kappa f (ν j) = j) ∧
      (∀ j > 0, tie f (ν j+1)) ∧
      Tendsto (fun j => (ν j:ℝ)/(j:ℝ)) atTop atTop) := by
  obtain ⟨SR⟩ := S μ inferInstance hw
  obtain ⟨RR⟩ := R μ inferInstance hw
  have E : ∀ e : ℝ, 0 < e → e < 1/8 → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ N H : ℕ, 0 < N → 0 < H →
      (∀ r : ℕ, 0 < r → μ.real {f | r ≤ kappa f N} ≤ Mtail c N H +
        C*(H:ℝ)^(1/2+3*e)/√(r:ℝ)) ∧
      (∫ f : Path, (kappa f N:ℝ) ∂μ) ≤ (N:ℝ)*Mtail c N H + C*√(N:ℝ)*(H:ℝ)^(1/2+3*e) := by
    intro e he he'
    obtain ⟨C,c,hC,hc,H,J⟩ := quantitative D T BH μ hw SR RR F he he'
    exact ⟨C,c,hC,hc,fun N H' _ hH => ⟨fun r hr => H N H' r hH hr,J N H' hH⟩⟩
  have H (δ : ℝ) (hd : 0 < δ) := rate_bridge μ kappa kappa_mono E hd
  refine ⟨?_, full_density (fun δ hd => (H δ hd).1) (I μ inferInstance hw)⟩
  intro δ hd
  obtain ⟨K,hK⟩ := (H δ hd).2
  refine ⟨max 1 K,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [hK] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg (Nat.cast_nonneg _) _))
end ER

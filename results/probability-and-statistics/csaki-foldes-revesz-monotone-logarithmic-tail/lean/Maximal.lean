import Crossings
import Dyadic
import Mathlib.Data.Nat.Log
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal
noncomputable section
namespace CFR
variable {Ω:Type*} [MeasurableSpace Ω]
def maxEvent (X:ℕ→Ω→ℝ) (r:ℕ) (x:ℝ) : Set Ω := {ω| ∃ k≤r,x<S X k ω}
/-- Classical one-sided Lévy maximal inequality for independent symmetric increments.
Gut, Probability: A Graduate Course, Ch.3 §7, Theorem 7.1, p139.
Also Gut–Stadtmüller (2008), Lemma 3.1(a), d=1. -/
def LevyInput (Ω:Type*) [MeasurableSpace Ω] : Prop :=
  ∀ (μ:Measure Ω) [IsProbabilityMeasure μ] (X:ℕ→Ω→ℝ),
    (∀ i,Measurable (X i)) → iIndepFun X μ →
    (∀ i, μ.map (fun ω=> -X i ω)=μ.map (X i)) →
    ∀ r:ℕ, 0<r → ∀ x:ℝ, 0≤x →
    μ.real (maxEvent X r x)≤2*μ.real {ω|x<S X r ω}
variable {μ:Measure Ω} [IsProbabilityMeasure μ]
variable (X:ℕ→Ω→ℝ) (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
variable (hl:∀ i,μ.map (X i)=gaussianReal 0 1)
include hm hl in
lemma symm_X (i:ℕ) : μ.map (fun ω=> -X i ω)=μ.map (X i) := by
  have h : μ.map (X i)=gaussianReal 0 ((1:ℕ):ℝ≥0) := by simpa using hl i
  exact (neg_law (hm i) h).trans h.symm
include hm hi hl
lemma max_bound (L:LevyInput Ω) {r:ℕ} (hr:0<r) {x:ℝ} (hx:0≤x) :
    μ.real (maxEvent X r x)≤2*Real.exp (-(x^2)/(2*(r:ℝ))) :=
  (L μ X hm hi (symm_X X hm hl) r hr x hx).trans
    (mul_le_mul_of_nonneg_left (upper_gauss (S_meas X hm r) hr (S_law X hm hi hl r) hx) (by norm_num))
lemma ae_no_g (L:LevyInput Ω) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop,S X k ω≤Blocks.g k := by
  let E := fun r:ℕ=>maxEvent X (2^(r+1)) (Blocks.g (2^r))
  have b : ∀ᶠ r:ℕ in atTop, μ.real (E r)≤2*Real.exp (-(Blocks.g (2^r)^2)/(2*((2^(r+1):ℕ):ℝ))) :=
    Filter.Eventually.of_forall (fun r=>max_bound X hm hi hl L (by positivity) (by unfold Blocks.g; positivity))
  have H := ae_avoid E _ Blocks.dyadic_sum b
  filter_upwards [H] with ω hw
  obtain ⟨R,hR⟩ := eventually_atTop.mp hw
  apply eventually_atTop.mpr
  refine ⟨2^R,?_⟩
  intro k hk
  let r := Nat.log 2 k
  have kp : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hr : R≤r := Nat.le_log_of_pow_le (by decide) hk
  have lo : 2^r ≤ k := Nat.pow_log_le_self _ kp.ne'
  have up : k<2^(r+1) := Nat.lt_pow_succ_log_self (by decide) k
  have N := hR r hr
  by_contra! h
  exact N ⟨k,up.le, (Blocks.g_strict.monotone lo).trans_lt h⟩
lemma ae_no_h (L:LevyInput Ω) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ∀ k≤Blocks.m (j+1), S X k ω≤Blocks.h (j+1) k := by
  let E := fun j:ℕ=>maxEvent X (Blocks.m (j+1)) (Real.sqrt (Blocks.n (j+1):ℝ))
  have hsum : Summable (fun j:ℕ=>4*((j:ℝ)+1)^(-(4:ℝ))) := by
    have H := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ)<4))
    have J := (summable_nat_add_iff 1).2 H
    have E' : (fun j:ℕ=>4*((j:ℝ)+1)^(-(4:ℝ))) = (fun j:ℕ=>(4:ℝ)*(((j+1:ℕ):ℝ)^(4:ℝ))⁻¹) := by
      funext j; push_cast; rw [Real.rpow_neg (by positivity)]
    rw [E']; exact J.mul_left _
  have B : ∀ᶠ j:ℕ in atTop, μ.real (E j)≤4*((j:ℝ)+1)^(-(4:ℝ)) := by
    filter_upwards [Blocks.m_gap] with j hj
    have hp : 0<Blocks.m (j+1) := (Nat.zero_le _).trans_lt hj
    have hn : 0<(Blocks.n (j+1):ℝ) := by exact_mod_cast Blocks.n_pos (Nat.succ_pos j)
    have hm' : 0<(Blocks.m (j+1):ℝ) := by exact_mod_cast hp
    have H:=max_bound X hm hi hl L hp (Real.sqrt_nonneg (Blocks.n (j+1):ℝ))
    rw [Real.sq_sqrt hn.le] at H
    change μ.real (E j)≤_
    refine H.trans ?_
    have ht : 0<(Blocks.n (j+1):ℝ)/(2*(Blocks.m (j+1):ℝ)) := by positivity
    have J : (Blocks.n (j+1):ℝ)/(2*(Blocks.m (j+1):ℝ))≤
        Real.exp ((Blocks.n (j+1):ℝ)/(2*(Blocks.m (j+1):ℝ))) := by
      have := Real.add_one_le_exp ((Blocks.n (j+1):ℝ)/(2*(Blocks.m (j+1):ℝ))); linarith
    have K := (inv_le_inv₀ (Real.exp_pos _) ht).mpr J
    have Q1 : (Blocks.m (j+1):ℝ)*((j:ℝ)+1)^4 ≤ Blocks.n (j+1) := by
      exact_mod_cast (Nat.div_mul_le_self (Blocks.n (j+1)) ((j+1)^4))
    calc 2*Real.exp (-(Blocks.n (j+1):ℝ)/(2*(Blocks.m (j+1):ℝ)))
        = 2*(Real.exp ((Blocks.n (j+1):ℝ)/(2*(Blocks.m (j+1):ℝ))))⁻¹ := by rw [neg_div,Real.exp_neg]
      _ ≤ 2*((Blocks.n (j+1):ℝ)/(2*(Blocks.m (j+1):ℝ)))⁻¹ := mul_le_mul_of_nonneg_left K (by norm_num)
      _ = 4*((Blocks.m (j+1):ℝ)/(Blocks.n (j+1):ℝ)) := by rw [inv_div]; ring
      _ ≤ _ := by
        rw [Real.rpow_neg (by positivity)]
        norm_num only [Real.rpow_ofNat]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [←one_div, div_le_div_iff₀ hn (by positivity),one_mul]
        exact Q1
  have H := ae_avoid E _ hsum B
  filter_upwards [H] with ω hw
  filter_upwards [hw] with j hj k hk
  exact (le_of_not_gt (fun h=>hj ⟨k,hk,h⟩)).trans (Blocks.h_lower (Nat.succ_pos j))
lemma ae_initial (L:LevyInput Ω) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ∀ k, Blocks.n j < k → k≤Blocks.m (j+1)→ S X k ω≤Blocks.a k := by
  filter_upwards [ae_no_g X hm hi hl L,ae_no_h X hm hi hl L] with ω hg hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  filter_upwards [hh,eventually_ge_atTop N] with j hj hjN k hk1 hk2
  have hNk : N ≤ k := hjN.trans ((Blocks.n_strict.id_le j).trans hk1.le)
  have hk3 : k≤Blocks.n (j+1) := hk2.trans (Nat.div_le_self _ _)
  rw [Blocks.a_block hk1 hk3]
  exact le_min (hN k hNk) (hj k hk2)
end CFR

import EndpointFinite
import Mathlib.Algebra.Order.Floor.Semiring
open Finset Filter
open scoped BigOperators Topology
namespace Erdos945

noncomputable def lengthScale (t : ℝ) := t / (Real.log t ^ 3 * Real.log (Real.log t))

theorem lengthScale_atTop : Tendsto lengthScale atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  let y := max x 1
  have hy : 0 < y := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hz : Tendsto (fun t : ℝ => Real.log t ^ 4 / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero
  have ha := hz.eventually_lt_const (show 0 < 1/y by positivity)
  have ht := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0
  filter_upwards [ha, ht, Real.tendsto_log_atTop.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℝ)] with t h₁ h₂ h₃ h₄
  have he := (div_lt_iff₀ h₄).1 h₁
  have h₅ : Real.log t ^ 3 * Real.log (Real.log t) ≤ Real.log t ^ 4 := by
    calc
      _ ≤ Real.log t ^ 3 * Real.log t :=
        mul_le_mul_of_nonneg_left (Real.log_le_self h₃.le) (by positivity)
      _ = _ := by ring
  have h₆ : y * (Real.log t ^ 3 * Real.log (Real.log t)) ≤ t := by
    have := mul_le_mul_of_nonneg_left h₅ hy.le
    have := mul_lt_mul_of_pos_left he hy
    field_simp [hy.ne'] at this
    nlinarith
  exact (le_max_left _ _).trans ((le_div_iff₀ (by positivity)).2 h₆)

theorem invert_eventual_log_bound (A d c : ℝ) (hA : 0 < A) (hc : 0 < c)
    (hcd : c < d) (hdA : d*A < 1)
    (H : ∀ᶠ k : ℕ in atTop, ∃ n : ℕ,
      Real.log (n+k:ℕ) ≤ A*(k:ℝ)*Real.log k^3*Real.log (Real.log k) ∧
        Set.InjOn (fun i => (n+i).divisors.card) (Icc 1 k : Finset ℕ)) :
    ∀ᶠ x : ℝ in atTop, ∃ n k : ℕ, (n+k:ℕ) ≤ x ∧
      c * lengthScale (Real.log x) ≤ (k:ℝ) ∧
      Set.InjOn (fun i => (n+i).divisors.card) (Icc 1 k : Finset ℕ) := by
  have hd : 0 < d := hc.trans hcd
  obtain ⟨K,hK⟩ := eventually_atTop.1 H
  have hs := lengthScale_atTop.comp Real.tendsto_log_atTop
  have hlarge := hs.eventually_gt_atTop (max ((K+1:ℕ)/d) (max (2/d) (1/(d-c))))
  have hlog := (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).eventually_ge_atTop (max 1 d)
  have hlog2 := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1
  filter_upwards [hlarge,hlog,hlog2,Real.tendsto_log_atTop.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℝ)] with x hy hx₁ hx₂ ht hx
  let t := Real.log x
  let g := lengthScale t
  let k := ⌊d*g⌋₊
  change max ((K+1:ℕ)/d) (max (2/d) (1/(d-c))) < g at hy
  have hg : 0 < g := (by positivity : 0 < 2/d).trans
    ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hy))
  have hkUpper : (k:ℝ) ≤ d*g := Nat.floor_le (by positivity)
  have hkLower : d*g < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hkK : K ≤ k := by
    have hh := (div_lt_iff₀ hd).1 ((le_max_left _ _).trans_lt hy)
    exact_mod_cast (show (K:ℝ) ≤ k by push_cast at hh; nlinarith)
  have hk2 : 1 < (k:ℝ) := by
    have hh := (div_lt_iff₀ hd).1
      ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hy))
    nlinarith
  have hkc : c*g ≤ (k:ℝ) := by
    have hh := (div_lt_iff₀ (sub_pos.2 hcd)).1
      ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hy))
    nlinarith
  have hD₁ : 1 ≤ Real.log t ^ 3 := one_le_pow₀ hx₂
  have hD₂ : d ≤ Real.log (Real.log t) := (le_max_right _ _).trans hx₁
  have hD₃ : 0 < Real.log (Real.log t) := hd.trans_le hD₂
  have hD : 0 < Real.log t ^ 3 * Real.log (Real.log t) := by
    exact mul_pos (pow_pos (zero_lt_one.trans_le hx₂) _) hD₃
  have hkt : (k:ℝ) ≤ t := by
    refine hkUpper.trans ?_
    change d * (t / (Real.log t^3 * Real.log (Real.log t))) ≤ t
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hD).2
    have hD' : d ≤ Real.log t^3 * Real.log (Real.log t) := hD₂.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hD₁ hD₃.le)
    simpa only [mul_comm d t] using mul_le_mul_of_nonneg_left hD' ht.le
  have hklog : 0 < Real.log (k:ℝ) := Real.log_pos hk2
  have hLt : Real.log (k:ℝ) ≤ Real.log t := Real.log_le_log (zero_lt_one.trans hk2) hkt
  have hLLt : Real.log (Real.log (k:ℝ)) ≤ Real.log (Real.log t) := Real.log_le_log hklog hLt
  have hh : A*(k:ℝ)*Real.log k^3*Real.log (Real.log k) ≤ A*d*t := by
    calc
      _ = (A*(k:ℝ)*Real.log k^3)*Real.log (Real.log k) := rfl
      _ ≤ (A*(k:ℝ)*Real.log k^3)*Real.log (Real.log t) :=
        mul_le_mul_of_nonneg_left hLLt (by positivity)
      _ ≤ (A*(d*g)*Real.log t^3)*Real.log (Real.log t) := by
        apply mul_le_mul_of_nonneg_right _ hD₃.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hkUpper hA.le)
          (pow_le_pow_left₀ hklog.le hLt 3) (by positivity) (by positivity)
      _ = (A*d)*(g*(Real.log t^3*Real.log (Real.log t))) := by ring
      _ = _ := by rw [show g*(Real.log t^3*Real.log (Real.log t)) = t from div_mul_cancel₀ _ hD.ne']
  obtain ⟨n,hlog,hinj⟩ := hK k hkK
  refine ⟨n,k,?_,hkc,hinj⟩
  have hne : (0:ℝ)<(n+k:ℕ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  apply (Real.log_le_log_iff hne hx).1
  refine hlog.trans (hh.trans ?_)
  change A*d*t ≤ t
  rw [mul_comm A d]
  simpa only [one_mul] using (mul_le_mul_of_nonneg_right hdA.le ht.le)

#print axioms invert_eventual_log_bound
end Erdos945

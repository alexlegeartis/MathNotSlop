import Base
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
open Filter Real
open scoped Topology
namespace ErdosGap
private lemma tail_small {s y ε : ℝ} (hs : 0 < s) (hy : 0 < y) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 * exp y * exp (-(s*y)*(n:ℝ)) / (exp y-1) < ε/4 := by
  have ht : Tendsto (fun n : ℕ => -(s*y)*(n:ℝ)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr (mul_pos hs hy))).mpr tendsto_natCast_atTop_atTop
  have H := ((Real.tendsto_exp_atBot.comp ht).const_mul (2*exp y)).div_const (exp y-1)
  simp only [Function.comp_def,mul_zero,zero_div] at H
  exact H.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε/4))

private lemma combine (markov : MarkovInput) {p q : Polynomial ℝ} {M c u : ℝ}
    {m n : ℕ} (hm : m ≤ n) (hm' : (m:ℝ) ≤ c*n)
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ m) (hM : 0 ≤ M) (hu : 0 ≤ u)
    (h : Bound p M) (he : Bound (p-q) (u*M)) :
    Bound p.derivative ((c^2*(1+u)+u)*(n:ℝ)^2*M) := by
  have hq' : Bound q (M+u*M) := by
    intro x hx
    have H := he x hx
    rw [Polynomial.eval_sub] at H
    exact (abs_le.mpr (by constructor <;> linarith [(abs_le.mp (h x hx)).1,
      (abs_le.mp (h x hx)).2,(abs_le.mp H).1,(abs_le.mp H).2]))
  have hsub := (Polynomial.natDegree_sub_le p q).trans (max_le hp (hq.trans hm))
  have hs : (m:ℝ)^2*(M+u*M) ≤ (c*n)^2*(M+u*M) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm' 2) (by positivity)
  intro x hx
  have hA := markov q m _ hq hq' x hx
  have hB := markov (p-q) n _ hsub he x hx
  rw [Polynomial.derivative_sub,Polynomial.eval_sub] at hB
  have H := add_le_add (hA.trans hs) hB
  calc
    _ = |q.derivative.eval x + (p.derivative.eval x - q.derivative.eval x)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (H.trans_eq (by ring))

theorem truncation (markov : MarkovInput) (cheb : ChebApproxInput)
    {δ y : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hy : 0 < y) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (p : Polynomial ℝ) (M : ℝ), 0 ≤ M →
      p.natDegree ≤ n → Bound p M →
      (∀ z : ℂ, |z.im| ≤ y → ‖t p z‖ ≤ M * Real.exp ((1-δ)*n*y)) →
      Bound p.derivative (((1-δ)^2+ε)*(n:ℝ)^2*M) := by
  let s := min (δ/2) (ε/6)
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hs1 : s ≤ δ/2 := min_le_left _ _
  have hs2 : s ≤ ε/6 := min_le_right _ _
  let c := 1-δ+s
  have hc : 0 ≤ c := by unfold c; linarith
  have hc1 : c ≤ 1 := by unfold c; linarith
  have hsmall : c^2*(1+ε/4)+ε/4 ≤ (1-δ)^2+ε := by
    have hsq : c^2 ≤ 1 := by nlinarith
    have hgap : c^2-(1-δ)^2 ≤ 2*s := by
      have hh := mul_le_mul_of_nonneg_right (show c+(1-δ) ≤ 2 by linarith) hs.le
      unfold c at hh ⊢
      nlinarith
    nlinarith only [hgap,hs2,he,mul_le_mul_of_nonneg_right hsq he.le]
  obtain ⟨N,hN⟩ := eventually_atTop.1 (tail_small hs hy he)
  refine ⟨N,?_⟩
  intro n hn p M hM hp hb hstrip
  let m := ⌊c*(n:ℝ)⌋₊
  have hm' : (m:ℝ) ≤ c*n := Nat.floor_le (by positivity)
  have hm : m ≤ n := by
    exact_mod_cast hm'.trans (mul_le_of_le_one_left (by positivity) hc1)
  have hf : c*n < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hpow : (1-δ)*n*y + -(m:ℝ)*y ≤ y + -(s*y)*n := by
    unfold c at hf
    nlinarith only [mul_le_mul_of_nonneg_right hf.le hy.le]
  obtain ⟨q,hq,her⟩ := cheb p y (M * Real.exp ((1-δ)*n*y)) hy (by positivity) hstrip m
  have hden : 0 < exp y-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
  have hrem : Bound (p-q) (ε/4*M) := by
    intro x hx
    refine (her x hx).trans ?_
    calc
      _ = 2*M*exp ((1-δ)*n*y + -(m:ℝ)*y)/(exp y-1) := by rw [Real.exp_add]; ring
      _ ≤ 2*M*exp (y + -(s*y)*n)/(exp y-1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr hpow) (by positivity)) hden.le
      _ = 2*exp y*exp (-(s*y)*n)/(exp y-1)*M := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hN n hn).le hM
  intro x hx
  exact (combine (u := ε/4) markov hm hm' hp hq hM (by positivity) hb hrem x hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)) hM)
end ErdosGap

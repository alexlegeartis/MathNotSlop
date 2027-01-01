import Pole
import Quotient
import ShiftBridge
import Tail
open Filter Topology Polynomial
open scoped BigOperators
namespace Synge
noncomputable section
lemma translate_tendsto (x : ℂ) :
    Tendsto (fun w : ℂ => x+w) (𝓝[≠] (0:ℂ)) (𝓝[≠] x) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · have hc : ContinuousAt (fun w : ℂ => x+w) 0 := by fun_prop
    have hh : Tendsto (fun w : ℂ => x+w) (𝓝 0) (𝓝 x) := by simpa only [add_zero] using hc.tendsto
    exact hh.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hn : w≠0 := hw
    change x+w≠x
    intro he
    apply hn
    linear_combination he
lemma scale_tendsto (a : ℂ) (ha : a≠0) :
    Tendsto (fun w : ℂ => a*w) (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · have hc : ContinuousAt (fun w : ℂ => a*w) 0 := by fun_prop
    have he : Tendsto (fun w : ℂ => a*w) (𝓝 0) (𝓝 0) := by simpa only [mul_zero] using hc.tendsto
    exact he.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact mul_ne_zero ha (show w≠0 from hw)
lemma B_meromorphic : Meromorphic B := by
  intro z
  unfold B g H theta
  fun_prop
lemma DP_meromorphic {f : ℂ → ℂ} (h : Meromorphic f) : Meromorphic (DP f) := by
  intro z
  unfold DP
  exact analyticAt_id.meromorphicAt.mul (h z).deriv
lemma DL_meromorphic (a : ℕ → ℂ) (r : ℕ) : Meromorphic (DL a r B) := by
  have hh (i : ℕ) : Meromorphic ((DP^[i]) B) := by
    induction i with
    | zero => exact B_meromorphic
    | succ i ih => rw [Function.iterate_succ_apply']; exact DP_meromorphic ih
  intro z
  unfold DL
  exact MeromorphicAt.fun_sum (fun i _ => (MeromorphicAt.const _ _).mul (hh i z))
lemma ratio_meromorphic (j : ℕ) (p q : Expr) : Meromorphic (rational j p q) :=
  fun z => ((ep_analytic j p z).meromorphicAt).div ((ep_analytic j q z).meromorphicAt)
lemma sigma_meromorphic {f : ℂ → ℂ} (hf : Meromorphic f) :
    Meromorphic (fun z => f (4*z)) := by
  intro z
  exact (hf (4*z)).comp_analyticAt (analyticAt_const.mul analyticAt_id)
lemma denominator_nondegenerate {j : ℕ} {q : Expr}
    (hq : ¬ ep j q =ᶠ[𝓝 (0:ℂ)] (fun _ => 0)) :
    ¬ exprF j q (x j) =ᶠ[𝓝 (0:ℂ)] (fun _ => 0) := by
  intro H
  have ht : Tendsto (fun z : ℂ => z-x j) (𝓝 (x j)) (𝓝 (0:ℂ)) := by
    have hc : ContinuousAt (fun z : ℂ => z-x j) (x j) := by fun_prop
    simpa only [sub_self] using hc.tendsto
  have hh := H.comp_tendsto ht
  have he : ep j q =ᶠ[𝓝 (x j)] (fun _ => 0) := by
    filter_upwards [hh] with z hz
    change exprF j q (x j) (z-x j)=0 at hz
    have hp := expr_phase j 0 q (z-x j)
    simp only [zero_add,add_sub_cancel] at hp
    rw [hp]
    exact hz
  have hp := propagate (fun z => (ep_analytic j q z).meromorphicAt)
    (fun z => MeromorphicAt.const 0 z) (he.filter_mono nhdsWithin_le_nhds) 0
  exact hq (analytic_deleted_eq (ep_analytic j q 0) analyticAt_const hp)
lemma compare_poles {U W : ℂ → ℂ} {l h : ℕ}
    (hU : AnalyticAt ℂ U 0) (hW : AnalyticAt ℂ W 0) (h0 : U 0≠0)
    (he : ∀ᶠ w in 𝓝[≠] (0:ℂ), U w/w^l=W w/w^h) :
    l≤h ∧ tc W (h-l)=U 0 := by
  by_cases hl : l≤h
  · have hh : W =ᶠ[𝓝[≠] (0:ℂ)] (fun w => w^(h-l)*U w) := by
      filter_upwards [he,self_mem_nhdsWithin] with w hw hne
      have hn : w≠0 := hne
      calc
        W w = W w / w^h * w^h := (div_mul_cancel₀ _ (pow_ne_zero _ hn)).symm
        _ = U w / w^l * (w^(h-l) * w^l) := by rw [← hw, ← pow_add, Nat.sub_add_cancel hl]
        _ = w^(h-l) * U w := by rw [mul_left_comm, div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    have hh' := analytic_deleted_eq hW ((analyticAt_id.pow _).mul hU) hh
    refine ⟨hl,?_⟩
    change W =ᶠ[𝓝 (0:ℂ)] (fun w : ℂ => w^(h-l)*U w) at hh'
    rw [tc_congr hh',tc_pow_mul hU,if_pos le_rfl,Nat.sub_self,tc_zero]
  · have hh : U =ᶠ[𝓝[≠] (0:ℂ)] (fun w => w^(l-h)*W w) := by
      have hl' : h≤l := by omega
      filter_upwards [he,self_mem_nhdsWithin] with w hw hne
      have hn : w≠0 := hne
      calc
        U w = U w / w^l * w^l := (div_mul_cancel₀ _ (pow_ne_zero _ hn)).symm
        _ = W w / w^h * (w^(l-h) * w^h) := by rw [hw, ← pow_add, Nat.sub_add_cancel hl']
        _ = w^(l-h) * W w := by rw [mul_left_comm, div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    have H := (analytic_deleted_eq hU ((analyticAt_id.pow _).mul hW) hh).self_of_nhds
    exfalso
    apply h0
    simpa [Nat.sub_ne_zero_of_lt (by omega : h<l)] using H
theorem no_coboundary (r : ℕ) (a : ℕ → ℂ) (ha : a r≠0) (j : ℕ) (p q : Expr)
    (hq : ¬ ep j q =ᶠ[𝓝 (0:ℂ)] (fun _ => 0))
    (he : DL a r B =ᶠ[𝓝[≠] (0:ℂ)] (fun z => rational j p q z-rational j p q (4*z))) :
    False := by
  let Q := quotient_data p q (denominator_nondegenerate hq)
  let ell := r+1
  let c : ℂ := a r*(2*(-1:ℂ)^r*(r.factorial:ℂ))
  have hc : c≠0 := mul_ne_zero ha (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) (by exact_mod_cast r.factorial_ne_zero))
  let k := Q.h-ell
  obtain ⟨A,hA⟩ := Q.coefficient k
  let den : ℂ[X] := Q.d^(k+1)*X^ell
  have hden : den≠0 := mul_ne_zero (pow_ne_zero _ Q.d_ne) (pow_ne_zero _ X_ne_zero)
  have heall := propagate (DL_meromorphic a r)
    ((ratio_meromorphic j p q).fun_sub (sigma_meromorphic (ratio_meromorphic j p q))) he
  apply no_shift_on_infinite A den (4:ℂ) c (by norm_num) four_inj hc hden (tail_infinite j)
  rintro xx ⟨n,rfl⟩ hx hx'
  let X0 := x (n+j)
  have hX0 : X0≠0 := x_ne _
  have hxD : Q.d.eval X0≠0 := by
    intro hh
    apply hx
    simp [den,show x (n+j)=X0 from rfl,hh]
  have hxD4 : Q.d.eval (4*X0)≠0 := by
    intro hh
    apply hx'
    simp [den,show 4*x (n+j)=4*X0 from rfl,hh]
  have hx_succ : x (n+1+j)=4*X0 := by
    have h : n+1+j=n+j+1 := by omega
    rw [h,x_succ]
  obtain ⟨U,hU,hU0,hpole⟩ := DL_pole (n+j) r a
  have hUval : U 0=c*X0^ell := by rw [hU0]; unfold c X0 ell; ring
  have hU0ne : U 0≠0 := by rw [hUval]; exact mul_ne_zero hc (pow_ne_zero _ hX0)
  let W := fun w => Q.N X0 w - (4:ℂ)⁻¹^Q.h * Q.N (4*X0) (4*w)
  have hW : AnalyticAt ℂ W 0 := by
    apply (Q.analytic X0 hxD).sub
    apply analyticAt_const.mul
    have hh : AnalyticAt ℂ (fun w : ℂ => 4*w) 0 := analyticAt_const.mul analyticAt_id
    simpa only [Function.comp_def] using (Q.analytic (4*X0) hxD4).comp_of_eq hh (by simp)
  have hrep := Q.representation n hxD
  have hrep4 := Q.representation (n+1) (by rwa [hx_succ])
  rw [hx_succ] at hrep4
  have hrep4' := (scale_tendsto 4 (by norm_num)).eventually hrep4
  have hE := (translate_tendsto X0).eventually (heall X0)
  have loc : ∀ᶠ w in 𝓝[≠] (0:ℂ), U w/w^ell=W w/w^Q.h := by
    filter_upwards [hpole,hE,hrep,hrep4'] with w hw hew h1 h2
    change DL a r B (X0+w) = rational j p q (X0+w)-rational j p q (4*(X0+w)) at hew
    change rational j p q (X0+w) = Q.N X0 w / w^Q.h at h1
    change rational j p q (4*X0+4*w) = Q.N (4*X0) (4*w) / (4*w)^Q.h at h2
    change DL a r B (X0+w) = U w / w^ell at hw
    rw [← hw, hew, mul_add, h1, h2]
    unfold W
    simp only [mul_pow, inv_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  obtain ⟨hle,hTc⟩ := compare_poles hU hW hU0ne loc
  have hK : k+ell=Q.h := Nat.sub_add_cancel hle
  change tc W k=U 0 at hTc
  rw [hUval] at hTc
  unfold W at hTc
  have han4 : AnalyticAt ℂ (fun w => Q.N (4*X0) (4*w)) 0 := by
    have hh : AnalyticAt ℂ (fun w : ℂ => 4*w) 0 := analyticAt_const.mul analyticAt_id
    simpa only [Function.comp_def] using (Q.analytic (4*X0) hxD4).comp_of_eq hh (by simp)
  have hanM : AnalyticAt ℂ (fun w : ℂ => (4:ℂ)⁻¹^Q.h * Q.N (4*X0) (4*w)) 0 := analyticAt_const.mul han4
  rw [tc_sub (Q.analytic X0 hxD) hanM,tc_const_mul,
    tc_scale (Q.analytic (4*X0) hxD4),hA _ hxD,hA _ hxD4] at hTc
  have hpow : (4:ℂ)⁻¹^Q.h*(4:ℂ)^k=(4:ℂ)⁻¹^ell := by
    calc
      _ = ((4:ℂ)⁻¹^k*(4:ℂ)^k)*(4:ℂ)⁻¹^ell := by rw [←hK,pow_add]; ring
      _ = _ := by rw [←mul_pow,inv_mul_cancel₀ (by norm_num : (4:ℂ)≠0),one_pow,one_mul]
  rw [← mul_assoc,hpow] at hTc
  change A.eval X0 / den.eval X0 - A.eval (4*X0) / den.eval (4*X0) = c
  simp only [den,eval_mul,eval_pow,eval_X]
  rw [mul_pow]
  have hfinal := congrArg (fun w : ℂ => w/X0^ell) hTc
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hX0)] at hfinal
  convert hfinal using 1 <;> simp only [inv_pow, div_eq_mul_inv, mul_inv_rev] <;> ring
end
end Synge

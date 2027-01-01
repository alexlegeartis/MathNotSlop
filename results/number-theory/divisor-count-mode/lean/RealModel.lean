import CoefSD
import Products
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open Filter Finset Set Real
open scoped BigOperators Topology
namespace DivisorMode

def realF (H:ℂ→ℂ) (r:ℝ) : ℝ := (H (r:ℂ)).re
lemma realF_deriv {H:ℂ→ℂ} (hH:Differentiable ℂ H) (r:ℝ) : HasDerivAt (realF H) (realF (deriv H) r) r :=by
  exact (hH (r:ℂ)).hasDerivAt.real_of_complex
lemma realF_contDiff {H:ℂ→ℂ} (hH:Differentiable ℂ H) {n:WithTop ℕ∞}:ContDiff ℝ n (realF H):=hH.contDiff.real_of_complex
lemma realF_deriv_eq {H:ℂ→ℂ} (hH:Differentiable ℂ H) : deriv (realF H)=realF (deriv H):=funext (fun r=>(realF_deriv hH r).deriv)
lemma realF_second_eq {H:ℂ→ℂ} (hH:Differentiable ℂ H) : deriv (deriv (realF H))=realF (deriv (deriv H)):=by rw [realF_deriv_eq hH,realF_deriv_eq hH.deriv]

lemma polyA_one (x:ℕ):(polyA x).eval 1=(x:ℂ):=by
  unfold polyA; rw [Polynomial.eval_finsetSum]; simp [index]
lemma polyF_one (x:ℕ):(polyF x).eval 1=(((index x).filter (fun n=>powTwo (tau n))).card:ℂ):=by
  unfold polyF; rw [Polynomial.eval_finsetSum]; simp
lemma sd_at_one_limit {P:ℕ→Polynomial ℂ} {H:ℂ→ℂ} (h:HasSD P H) :
    Tendsto (fun x:ℕ=>(P x).eval 1/(x:ℂ)) atTop (𝓝 (H 1)) := by
  obtain ⟨K,hK,hsd⟩:=h
  have Had: Tendsto (fun x:ℕ=>K*Real.exp (-(lam x))) atTop (𝓝 0):=by
    have Hexp:=Real.tendsto_exp_neg_atTop_nhds_zero.comp lam_tendsto
    simpa [Function.comp_def,Pi.mul_apply] using (tendsto_const_nhds (x:=K)).mul Hexp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ Had
  filter_upwards [eventually_ge_atTop (2:ℕ)] with x hx
  have Hbd:=hsd x hx 1 (by norm_num)
  simp at Hbd
  norm_num at Hbd
  have hx0:0<(x:ℝ):=by exact_mod_cast (show 0<x by omega)
  have he:‖(P x).eval 1/(x:ℂ)-H 1‖=‖(P x).eval 1-(x:ℂ)*H 1‖/(x:ℝ):=by
    rw [show (P x).eval 1/(x:ℂ)-H 1=((P x).eval 1-(x:ℂ)*H 1)/(x:ℂ) by field_simp [show (x:ℂ)≠0 by exact_mod_cast hx0.ne'],norm_div,Complex.norm_natCast]
  rw [he]; apply (div_le_iff₀ hx0).mpr; simpa [mul_assoc,mul_comm,mul_left_comm] using Hbd
lemma A_one (h:SelbergPrior):A 1=1:=by
  have H:=sd_at_one_limit (sdA h)
  have HH:Tendsto (fun x:ℕ=>(polyA x).eval 1/(x:ℂ)) atTop (𝓝 1):=by
    apply tendsto_const_nhds.congr' _
    filter_upwards [eventually_gt_atTop (0:ℕ)] with x hx
    rw [polyA_one,div_self (by exact_mod_cast hx.ne')]
  exact tendsto_nhds_unique H HH

-- Classical squarefree density (Hildebrand, Analytic Number Theory,
-- §2.4.3 Eq.(2.16), or elementary Möbius inversion).
def SquarefreePrior : Prop := Tendsto (fun x:ℕ=>(((index x).filter (fun n=>Squarefree n)).card:ℝ)/(x:ℝ)) atTop (𝓝 (6/Real.pi^2))
lemma squarefree_powTwo {n:ℕ} (hn:0<n) (hs:Squarefree n):powTwo (tau n):=by
  apply (powTwo_iff_exists _).mpr
  refine ⟨n.primeFactors.card,?_⟩
  unfold tau; rw [Nat.card_divisors hn.ne']
  have h (p:ℕ) (hp:p∈n.primeFactors):n.factorization p=1:=by
    have hpos:0<n.factorization p:=by
      rw [←Nat.support_factorization] at hp; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    exact le_antisymm (hs.natFactorization_le_one p) hpos
  calc
    _=∏ _p∈n.primeFactors,2:=by apply prod_congr rfl; intro p hp; rw [h p hp]
    _=_:=by simp
lemma C_lower (h:SelbergPrior) (hq:SquarefreePrior):6/Real.pi^2≤C:=by
  have H:=Complex.continuous_re.continuousAt.tendsto.comp (sd_at_one_limit (sdF h))
  have Hl:Tendsto (fun x:ℕ=>(((index x).filter (fun n=>powTwo (tau n))).card:ℝ)/(x:ℝ)) atTop (𝓝 C):=by
    simpa [Function.comp_def,polyF_one,←Complex.ofReal_natCast,←Complex.ofReal_div] using H
  apply le_of_tendsto_of_tendsto hq Hl
  apply Eventually.of_forall; intro x
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_card (show (index x).filter (fun n=>Squarefree n)⊆(index x).filter (fun n=>powTwo (tau n)) from fun n hn=>by
    obtain ⟨hi,hs⟩:=mem_filter.mp hn; exact mem_filter.mpr ⟨hi,squarefree_powTwo (by have:1≤n:=(mem_Icc.mp hi).1;omega) hs⟩))
lemma C_gt_half (h:SelbergPrior) (hq:SquarefreePrior):1/2<C:=by
  have hp:=Real.pi_lt_d2
  have H: (Real.pi)^2<12:=by nlinarith [Real.pi_pos]
  exact ((lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr (by linarith)).trans_le (C_lower h hq)
lemma C_le_one (h:SelbergPrior):C≤1:=by
  have H:=Complex.continuous_re.continuousAt.tendsto.comp (sd_at_one_limit (sdF h))
  have Hl:Tendsto (fun x:ℕ=>(((index x).filter (fun n=>powTwo (tau n))).card:ℝ)/(x:ℝ)) atTop (𝓝 C):=by
    simpa [Function.comp_def,polyF_one,←Complex.ofReal_natCast,←Complex.ofReal_div] using H
  apply le_of_tendsto Hl
  filter_upwards [eventually_gt_atTop (0:ℕ)] with x hx
  have hcard:((index x).filter (fun n=>powTwo (tau n))).card≤x:= (card_filter_le _ _).trans (by simp [index])
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast hcard)
lemma F_one_real (h:SelbergPrior): F 1=(C:ℂ):=by
  have H:=Complex.continuous_im.continuousAt.tendsto.comp (sd_at_one_limit (sdF h))
  have HH:Tendsto (fun _x:ℕ=>(0:ℝ)) atTop (𝓝 ((F 1).im)):=by
    simpa [Function.comp_def,polyF_one,←Complex.ofReal_natCast,←Complex.ofReal_div] using H
  have he:(F 1).im=0:=tendsto_nhds_unique HH tendsto_const_nhds
  apply Complex.ext <;> simp [C,he]
lemma c_real (h:SelbergPrior):c=realF (deriv F) 1/C:=by
  unfold c; rw [F_one_real h]; simpa [realF] using Complex.div_ofReal_re (deriv F 1) C

-- Expose real normalized expansions of the exact count arrays.
def ratioCount (N:ℕ→ℕ→ℕ) (x k:ℕ) : ℝ := (N x k:ℝ)/((x:ℝ)*pois (lam x) k)
def shiftReal (H:ℂ→ℂ) (r:ℝ) : ℝ := -r*realF (deriv (deriv H)) r/2
def RealExpanded (N:ℕ→ℕ→ℕ) (H:ℂ→ℂ) : Prop := ∃ D:ℝ,0≤D ∧ ∀ᶠ x:ℕ in atTop,
    ∀ k:ℕ,central x k→|ratioCount N x k-(realF H ((k:ℝ)/lam x)+shiftReal H ((k:ℝ)/lam x)/lam x)|≤D/(lam x)^2
lemma real_expand {N:ℕ→ℕ→ℕ} {P:ℕ→Polynomial ℂ} {H:ℂ→ℂ} (hc:∀ x k,(P x).coeff k=(N x k:ℂ)) (h:Expanded P H):RealExpanded N H:=by
  obtain ⟨D,hD,Hex⟩:=h; refine ⟨D,hD,?_⟩
  filter_upwards [Hex,lam_eventually_pos] with x hx hl
  intro k hk
  have Hb:=hx k hk
  have HH:|(normal P x k-corrected H ((k:ℝ)/lam x) (lam x)).re|≤D/(lam x)^2:= (Complex.abs_re_le_norm _).trans Hb
  have Hn:(normal P x k).re=ratioCount N x k:=by
    unfold normal ratioCount; rw [hc,←Complex.ofReal_natCast,←Complex.ofReal_div,Complex.ofReal_re]
  have Hc:(corrected H ((k:ℝ)/lam x) (lam x)).re=realF H ((k:ℝ)/lam x)+shiftReal H ((k:ℝ)/lam x)/lam x:=by
    unfold corrected realF shiftReal
    rw [Complex.sub_re,show 2*(lam x:ℂ)=((2*lam x:ℝ):ℂ) by push_cast;ring,Complex.div_ofReal_re,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    simp only [realF]
    ring
  rwa [Complex.sub_re,Hn,Hc] at HH
end DivisorMode

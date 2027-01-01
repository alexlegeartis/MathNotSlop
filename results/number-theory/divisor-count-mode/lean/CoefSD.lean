import StirlingBase
import Poly

noncomputable section
open Filter Finset Set Real
open scoped BigOperators Topology
namespace DivisorMode

def central (x k:ℕ) : Prop := 0<k ∧ (1/2:ℝ)≤(k:ℝ)/lam x ∧ (k:ℝ)/lam x≤3/2
def normal (P:ℕ→Polynomial ℂ) (x k:ℕ) : ℂ := (P x).coeff k/((x:ℝ)*pois (lam x) k:ℝ)
def corrected (H:ℂ→ℂ) (r l:ℝ) : ℂ := H r-r*deriv (deriv H) r/(2*(l:ℂ))
def Expanded (P:ℕ→Polynomial ℂ) (H:ℂ→ℂ) : Prop := ∃ D:ℝ,0≤D ∧ ∀ᶠ x:ℕ in atTop,
    ∀ k:ℕ,central x k→‖normal P x k-corrected H ((k:ℝ)/lam x) (lam x)‖≤D/(lam x)^2

-- Transfer the actual input SD error to coefficients. Cauchy's crude
-- maximum bound on the saddle circle suffices, since the error has e^-l.
theorem transfer_expansion {P:ℕ→Polynomial ℂ} {H:ℂ→ℂ} (hH:Differentiable ℂ H)
    (hSD:HasSD P H) (hSt:StirlingPrior) : Expanded P H:=by
  obtain ⟨K,hK,hsd⟩:=hSD
  obtain ⟨D,hD,N,hN⟩:=stirling_upper hSt
  obtain ⟨E,hE,hex⟩:=central_expansion H hH
  refine ⟨2*K*D+E,by positivity,?_⟩
  have he:∀ᶠ l:ℝ in atTop,l^3*Real.exp (-l)≤1:=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop (2:ℕ),lam_eventually_pos,lam_tendsto.eventually (eventually_ge_atTop (2*(N:ℝ))),lam_tendsto.eventually he] with x hx hl hln hle
  intro k hk
  obtain ⟨hk0,hlo,hhi⟩:=hk
  let l:=lam x
  let r:ℝ:=(k:ℝ)/l
  have hl0:0<l:=hl
  have hr0:0<r:=div_pos (by exact_mod_cast hk0) hl0
  have hx0:0<(x:ℝ):=by exact_mod_cast (show 0<x by omega)
  have hkR:0<(k:ℝ):=by exact_mod_cast hk0
  have hkN:N≤k:=by
    have H:= (le_div_iff₀ hl0).mp hlo; exact_mod_cast (show (N:ℝ)≤k by linarith)
  let err:=fun z:ℂ=>(P x).eval z-(x:ℂ)*Complex.exp ((z-1)*(l:ℂ))*H z
  have herr:Differentiable ℂ err:=by unfold err; exact (poly_eval_diff (P x)).sub (((by fun_prop : Differentiable ℂ (fun z:ℂ=>Complex.exp ((z-1)*(l:ℂ)))).const_mul (x:ℂ)).mul hH)
  have hcircle (z:ℂ) (hz:‖z‖=r):‖err z‖≤K*(x:ℝ)*Real.exp ((r-2)*l):=by
    have hz2:‖z‖≤2:=hz ▸ (hhi.trans (by norm_num))
    have hb:=hsd x hx z hz2
    have hp:z.re≤r:=by rw [←hz]; exact Complex.re_le_norm z
    unfold err l; refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    gcongr
  have Hc:=cauchy_coeff herr k hr0 hcircle
  have hEfun:Differentiable ℂ (fun z=>H z*Complex.exp ((l:ℂ)*z)):=hH.mul (by fun_prop)
  have herror:err=(fun z=>(P x).eval z-(x:ℂ)*Complex.exp (-(l:ℂ))*(H z*Complex.exp ((l:ℂ)*z))):=by
    funext z; unfold err; rw [show (z-1)*(l:ℂ)=-(l:ℂ)+(l:ℂ)*z by ring,Complex.exp_add]; ring
  have htc:tc err k=(P x).coeff k-(x:ℂ)*Complex.exp (-(l:ℂ))*tc (fun z=>H z*Complex.exp ((l:ℂ)*z)) k:=by
    rw [herror,tc_sub (poly_eval_diff (P x)) (hEfun.const_mul _),poly_tc,tc_const_mul hEfun]
  have hnpos:0<(x:ℝ)*pois l k:=mul_pos hx0 (pois_pos hl0 k)
  have hterm:normal P x k-tc (fun z=>H z*Complex.exp ((l:ℂ)*z)) k/(poch l k:ℂ)=tc err k/((x:ℝ)*pois l k:ℝ):=by
    rw [htc]; unfold normal; change (P x).coeff k/((x:ℝ)*pois l k:ℝ)-tc (fun z=>H z*Complex.exp ((l:ℂ)*z)) k/(poch l k:ℂ)=_; unfold pois
    -- source normalizer is x exp(-λ) λ^k/k!
    have he:Complex.exp (-(l:ℂ))=(Real.exp (-l):ℂ):=by rw [←Complex.ofReal_neg,←Complex.ofReal_exp]
    rw [he]; push_cast
    field_simp [show (x:ℂ)≠0 by exact_mod_cast hx0.ne',show (Real.exp (-l):ℂ)≠0 by exact_mod_cast (Real.exp_pos _).ne',show (poch l k:ℂ)≠0 by exact_mod_cast (poch_pos hl0 k).ne'] <;> ring
  have hb:‖normal P x k-tc (fun z=>H z*Complex.exp ((l:ℂ)*z)) k/(poch l k:ℂ)‖≤
      (K*(x:ℝ)*Real.exp ((r-2)*l)/r^k)/((x:ℝ)*pois l k) :=by
    rw [hterm,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hnpos]; exact div_le_div_of_nonneg_right Hc hnpos.le
  have hkfact:0<(k.factorial:ℝ):=by positivity
  have hrr:r*l=(k:ℝ):=by unfold r; field_simp [hl0.ne']
  have halg: (K*(x:ℝ)*Real.exp ((r-2)*l)/r^k)/((x:ℝ)*pois l k)=
      K*Real.exp (-l)*(k.factorial:ℝ)/( (k:ℝ)^k *Real.exp (-(k:ℝ))) :=by
    rw [show (r-2)*l=(k:ℝ)-2*l by nlinarith [hrr],Real.exp_sub]
    unfold pois poch r; rw [div_pow,show 2*l=l+l by ring,Real.exp_add,Real.exp_neg,Real.exp_neg]
    field_simp [hx0.ne',hl0.ne',hkR.ne',hkfact.ne',(Real.exp_pos l).ne',(Real.exp_pos (k:ℝ)).ne'] <;> ring
  rw [halg] at hb
  have hst := hN k hkN
  have Hbound:K*Real.exp (-l)*(k.factorial:ℝ)/((k:ℝ)^k*Real.exp (-(k:ℝ)))≤K*D*(k:ℝ)*Real.exp (-l):=by
    apply (div_le_iff₀ (by positivity)).mpr
    have H:=mul_le_mul_of_nonneg_left hst (show 0≤K*Real.exp (-l) by positivity)
    convert H using 1 <;> ring
  have hcentral: (k:ℝ)≤2*l:=by have H:=(div_le_iff₀ hl0).mp hhi; linarith
  have Hpow:l*Real.exp (-l)≤1/l^2:=by
    apply (le_div_iff₀ (by positivity)).mpr
    change l^3*Real.exp (-l)≤1 at hle
    calc
      _=l^3*Real.exp (-l):=by ring
      _≤_:=hle
  have HB:‖normal P x k-tc (fun z=>H z*Complex.exp ((l:ℂ)*z)) k/(poch l k:ℂ)‖≤2*K*D/l^2:=by
    refine hb.trans (Hbound.trans ?_)
    calc
      _≤2*K*D*(l*Real.exp (-l)):=by nlinarith [mul_le_mul_of_nonneg_left hcentral (show 0≤K*D*Real.exp (-l) by positivity)]
      _≤_:=by rw [←mul_one_div]; exact mul_le_mul_of_nonneg_left Hpow (by positivity)
  have HC:=hex l hl0 k hk0 hlo hhi
  have HC':‖tc (fun z=>H z*Complex.exp ((l:ℂ)*z)) k/(poch l k:ℂ)-corrected H r l‖≤E/l^2:=HC
  calc
    _≤‖normal P x k-tc (fun z=>H z*Complex.exp ((l:ℂ)*z)) k/(poch l k:ℂ)‖+
      ‖tc (fun z=>H z*Complex.exp ((l:ℂ)*z)) k/(poch l k:ℂ)-corrected H r l‖ := by
      rw [show normal P x k-corrected H r l=(normal P x k-tc (fun z=>H z*Complex.exp ((l:ℂ)*z)) k/(poch l k:ℂ))+(tc (fun z=>H z*Complex.exp ((l:ℂ)*z)) k/(poch l k:ℂ)-corrected H r l) by ring]
      exact norm_add_le _ _
    _≤_ := (add_le_add HB HC').trans_eq (by ring)
end DivisorMode

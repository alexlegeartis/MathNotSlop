import CoefSD
import ChernoffSign

noncomputable section
open Filter Finset Set Real
open scoped BigOperators Topology
namespace DivisorMode

def scale (x:ℕ) : ℝ := Real.sqrt (2*Real.pi*lam x)/(x:ℝ)
def scaledPois (x k:ℕ) : ℝ := Real.sqrt (2*Real.pi*lam x)*pois (lam x) k
lemma scale_nonneg (x:ℕ):0≤scale x:=by unfold scale; positivity
lemma ac_mgf (x k:ℕ) {s:ℝ} (hs:0≤s) : (Ac x k:ℝ)*s^k≤((polyA x).eval (s:ℂ)).re:=by
  unfold polyA; rw [Polynomial.eval_finsetSum]; simp only [Polynomial.eval_monomial,one_mul,Complex.re_sum,←Complex.ofReal_pow,Complex.ofReal_re]
  unfold Ac
  have he: ∑ n∈(index x).filter (fun n=>val (tau n)=k),s^(val (tau n))=(Ac x k:ℝ)*s^k:=by
    calc
      _ = ∑ _n∈(index x).filter (fun n=>val (tau n)=k),s^k:=by apply sum_congr rfl; intro n hn; rw [(mem_filter.mp hn).2]
      _ = _ :=by simp [Ac]
  change (Ac x k:ℝ)*s^k≤_; rw [←he]; apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)
lemma mgf_bound (sd:SelbergPrior) (s:ℝ) (hs:0<s) (hs2:s≤2) : ∃ K:ℝ,0≤K ∧ ∀ᶠ x:ℕ in atTop,
    ∀ k:ℕ,(Ac x k:ℝ)*s^k≤K*(x:ℝ)*Real.exp ((s-1)*lam x):=by
  obtain ⟨K,hK,H⟩:=sdA sd
  let D:=K+‖A s‖
  refine ⟨D,by unfold D;positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),lam_eventually_pos] with x hx hl
  intro k
  have Hb:=H x hx (s:ℂ) (by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs])
  have he: ‖(polyA x).eval (s:ℂ)‖≤K*(x:ℝ)*Real.exp ((s-2)*lam x)+(x:ℝ)*Real.exp ((s-1)*lam x)*‖A s‖:=by
    calc
      _≤‖(polyA x).eval (s:ℂ)-(x:ℂ)*Complex.exp (((s:ℂ)-1)*(lam x:ℂ))*A s‖+‖(x:ℂ)*Complex.exp (((s:ℂ)-1)*(lam x:ℂ))*A s‖:=by
        have he:(polyA x).eval (s:ℂ)=((polyA x).eval (s:ℂ)-(x:ℂ)*Complex.exp (((s:ℂ)-1)*(lam x:ℂ))*A s)+((x:ℂ)*Complex.exp (((s:ℂ)-1)*(lam x:ℂ))*A s):=by ring
        have H:=norm_add_le ((polyA x).eval (s:ℂ)-(x:ℂ)*Complex.exp (((s:ℂ)-1)*(lam x:ℂ))*A s) ((x:ℂ)*Complex.exp (((s:ℂ)-1)*(lam x:ℂ))*A s)
        simpa only [sub_add_cancel] using H
      _≤_:=by
        rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_exp]
        simpa [Complex.mul_re,Complex.sub_re] using add_le_add Hb (le_refl ((x:ℝ)*Real.exp ((s-1)*lam x)*‖A s‖))
  refine (ac_mgf x k hs.le).trans ((Complex.re_le_norm _).trans (he.trans ?_))
  have Hexp:Real.exp ((s-2)*lam x)≤Real.exp ((s-1)*lam x):=Real.exp_le_exp.mpr (by nlinarith)
  unfold D; nlinarith [mul_le_mul_of_nonneg_left Hexp (show 0≤K*(x:ℝ) by positivity)]

-- Uniform smallness of all valuation classes away from the central region;
-- works for all k, even when k grows much faster than lambda.
theorem valuation_tail (h:SelbergPrior) {ε η:ℝ} (he:0<ε) (hh:0<η) :
    ∀ᶠ x:ℕ in atTop,∀ k:ℕ, ε≤|(k:ℝ)/lam x-1|→scale x*(Ac x k:ℝ)≤η := by
  let d:=min (ε/2) (1/2:ℝ)
  have hd:0<d:=lt_min (by positivity) (by norm_num)
  have hd1:d≤1/2:=min_le_right _ _
  have hde:d<ε:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let s1:=1-d; let s2:=1+d
  have hs1:0<s1:=by unfold s1;linarith
  have hs2:0<s2:=by unfold s2;linarith
  have hsg1:s1-1-(1-ε)*Real.log s1<0:=chernoffSign hs1 (Or.inl ⟨by unfold s1;linarith,by unfold s1;linarith⟩)
  have hsg2:s2-1-(1+ε)*Real.log s2<0:=chernoffSign hs2 (Or.inr ⟨by unfold s2;linarith,by unfold s2;linarith⟩)
  let a:=-(s1-1-(1-ε)*Real.log s1); let b:=-(s2-1-(1+ε)*Real.log s2)
  have ha:0<a:=neg_pos.mpr hsg1
  have hb:0<b:=neg_pos.mpr hsg2
  obtain ⟨K1,hK1,H1⟩:=mgf_bound h s1 hs1 (by unfold s1;linarith)
  obtain ⟨K2,hK2,H2⟩:=mgf_bound h s2 hs2 (by unfold s2;linarith)
  have he1:Tendsto (fun l:ℝ=>K1*Real.sqrt (2*Real.pi)*l*Real.exp (-a*l)) atTop (𝓝 0):=by
    have H := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop ha)
    have HE : Tendsto (fun l:ℝ=>l*Real.exp (-a*l)) atTop (𝓝 0):=by
      have HH := H.div_const a
      simp only [zero_div] at HH
      apply HH.congr; intro l; simp [Function.comp_def]; field_simp [ha.ne'] <;> ring
    simpa [Pi.mul_apply,mul_assoc] using HE.const_mul (K1*Real.sqrt (2*Real.pi))
  have he2:Tendsto (fun l:ℝ=>K2*Real.sqrt (2*Real.pi)*l*Real.exp (-b*l)) atTop (𝓝 0):=by
    have H := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hb)
    have HE : Tendsto (fun l:ℝ=>l*Real.exp (-b*l)) atTop (𝓝 0):=by
      have HH := H.div_const b
      simp only [zero_div] at HH
      apply HH.congr; intro l; simp [Function.comp_def]; field_simp [hb.ne'] <;> ring
    simpa [Pi.mul_apply,mul_assoc] using HE.const_mul (K2*Real.sqrt (2*Real.pi))
  filter_upwards [H1,H2,lam_tendsto.eventually (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop (0:ℕ),lam_tendsto.eventually (he1.eventually (Iic_mem_nhds hh)),lam_tendsto.eventually (he2.eventually (Iic_mem_nhds hh))] with x h1 h2 hl hx hsmall1 hsmall2
  intro k hk
  let l:=lam x
  have hl0:0<l:=by linarith
  have hx0:0<(x:ℝ):=by exact_mod_cast hx
  have hsqrt:Real.sqrt (2*Real.pi*l)≤Real.sqrt (2*Real.pi)*l:=by
    rw [Real.sqrt_mul (by positivity : 0≤2*Real.pi)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply (Real.sqrt_le_iff).mpr; exact ⟨hl0.le,by nlinarith⟩
  change ε≤|(k:ℝ)/l-1| at hk
  rcases le_abs.mp hk with hhigh|hlow
  swap
  · have hkr:(k:ℝ)≤(1-ε)*l:=by
      have HH: (k:ℝ)/l≤1-ε:=by linarith
      exact (div_le_iff₀ hl0).mp HH
    have hslt:s1<1:=by unfold s1;linarith
    have hlog:Real.log s1<0:=Real.log_neg hs1 hslt
    have harg:(s1-1)*l-(k:ℝ)*Real.log s1≤ -a*l:=by
      unfold a; nlinarith [mul_le_mul_of_nonpos_right hkr hlog.le]
    have hbd:(Ac x k:ℝ)≤K1*(x:ℝ)*Real.exp (-a*l):=by
      have hh:=h1 k
      rw [show s1^k=Real.exp ((k:ℝ)*Real.log s1) by rw [Real.exp_nat_mul,Real.exp_log hs1]] at hh
      have H: (Ac x k:ℝ)≤K1*(x:ℝ)*Real.exp ((s1-1)*l-(k:ℝ)*Real.log s1):=by
        have HH:=(le_div_iff₀ (Real.exp_pos ((k:ℝ)*Real.log s1))).mpr hh
        simpa [Real.exp_sub,mul_div_assoc] using HH
      exact H.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by positivity))
    calc
      _≤scale x*(K1*(x:ℝ)*Real.exp (-a*l)):=mul_le_mul_of_nonneg_left hbd (scale_nonneg x)
      _=K1*Real.sqrt (2*Real.pi*l)*Real.exp (-a*l):=by unfold scale l; field_simp [hx0.ne'] <;> ring
      _≤K1*Real.sqrt (2*Real.pi)*l*Real.exp (-a*l):=by nlinarith [mul_le_mul_of_nonneg_right hsqrt (show 0≤K1*Real.exp (-a*l) by positivity)]
      _≤_:=hsmall1
  · have hkr:(1+ε)*l≤(k:ℝ):=by
      have HH:1+ε≤(k:ℝ)/l:=by linarith
      exact (le_div_iff₀ hl0).mp HH
    have hslt:1<s2:=by unfold s2;linarith
    have hlog:0<Real.log s2:=Real.log_pos hslt
    have harg:(s2-1)*l-(k:ℝ)*Real.log s2≤ -b*l:=by
      unfold b; nlinarith [mul_le_mul_of_nonneg_right hkr hlog.le]
    have hbd:(Ac x k:ℝ)≤K2*(x:ℝ)*Real.exp (-b*l):=by
      have hh:=h2 k; rw [show s2^k=Real.exp ((k:ℝ)*Real.log s2) by rw [Real.exp_nat_mul,Real.exp_log hs2]] at hh
      have H: (Ac x k:ℝ)≤K2*(x:ℝ)*Real.exp ((s2-1)*l-(k:ℝ)*Real.log s2):=by
        have HH:=(le_div_iff₀ (Real.exp_pos ((k:ℝ)*Real.log s2))).mpr hh
        simpa [Real.exp_sub,mul_div_assoc] using HH
      exact H.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by positivity))
    calc
      _≤scale x*(K2*(x:ℝ)*Real.exp (-b*l)):=mul_le_mul_of_nonneg_left hbd (scale_nonneg x)
      _=K2*Real.sqrt (2*Real.pi*l)*Real.exp (-b*l):=by unfold scale l; field_simp [hx0.ne'] <;> ring
      _≤K2*Real.sqrt (2*Real.pi)*l*Real.exp (-b*l):=by nlinarith [mul_le_mul_of_nonneg_right hsqrt (show 0≤K2*Real.exp (-b*l) by positivity)]
      _≤_:=hsmall2
end DivisorMode

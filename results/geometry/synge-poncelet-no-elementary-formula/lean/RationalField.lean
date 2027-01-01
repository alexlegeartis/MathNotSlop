import Expr
open Filter Topology
namespace Synge
noncomputable section
/-- A rational function of z and exp(iz/4^j), bivariate polynomials encoded by Expr. -/
def RF (f : ℂ → ℂ) : Prop :=
  ∃ (j : ℕ) (p q : Expr), (¬ ep j q =ᶠ[𝓝 (0:ℂ)] (fun _ => 0)) ∧
    f =ᶠ[𝓝[≠] (0:ℂ)] rational j p q
def RF0 (f : ℂ → ℂ) : Prop :=
  ∃ p q : Expr, ep 0 q 0≠0 ∧ f =ᶠ[𝓝 (0:ℂ)] rational 0 p q
lemma RF0_RF {f : ℂ → ℂ} (h : RF0 f) : RF f := by
  obtain ⟨p,q,hq,hf⟩ := h
  refine ⟨0,p,q,fun h => hq h.self_of_nhds,hf.filter_mono nhdsWithin_le_nhds⟩
lemma rf_poly (p : Expr) : RF0 (ep 0 p) :=
  ⟨p,.const 1,by simp [ep,Expr.ev],Eventually.of_forall (fun z => by simp [rational,ep,Expr.ev])⟩
lemma rf_const (c : ℂ) : RF0 (fun _ => c) := rf_poly (.const c)
lemma rf_id : RF0 (fun z => z) := rf_poly .X
lemma rf_E : RF0 (E 0) := rf_poly .Y
lemma rf_mul {f g : ℂ → ℂ} (hf : RF0 f) (hg : RF0 g) : RF0 (fun z => f z*g z) := by
  obtain ⟨p,q,hq,hf⟩ := hf
  obtain ⟨u,v,hv,hg⟩ := hg
  refine ⟨.mul p u,.mul q v,mul_ne_zero hq hv,?_⟩
  filter_upwards [hf,hg] with z h1 h2
  rw [h1,h2]
  simp only [rational,ep,Expr.ev,div_mul_div_comm]
lemma rf_add {f g : ℂ → ℂ} (hf : RF0 f) (hg : RF0 g) : RF0 (fun z => f z+g z) := by
  obtain ⟨p,q,hq,hf⟩ := hf
  obtain ⟨u,v,hv,hg⟩ := hg
  refine ⟨.add (.mul p v) (.mul u q),.mul q v,mul_ne_zero hq hv,?_⟩
  filter_upwards [hf,hg,(ep_analytic 0 q 0).continuousAt.eventually_ne hq,
    (ep_analytic 0 v 0).continuousAt.eventually_ne hv] with z h1 h2 hq' hv'
  rw [h1,h2]
  change ep 0 p z/ep 0 q z+ep 0 u z/ep 0 v z=
    (ep 0 p z*ep 0 v z+ep 0 u z*ep 0 q z)/(ep 0 q z*ep 0 v z)
  field_simp [hq',hv']
lemma rf_neg {f : ℂ → ℂ} (h : RF0 f) : RF0 (fun z => -f z) := by
  simpa only [neg_one_mul] using rf_mul (rf_const (-1)) h
lemma rf_sub {f g : ℂ → ℂ} (hf : RF0 f) (hg : RF0 g) : RF0 (fun z => f z-g z) := by
  simpa only [sub_eq_add_neg] using rf_add hf (rf_neg hg)
lemma rf_inv {f : ℂ → ℂ} (h : RF0 f) (hf : f 0≠0) : RF0 (fun z => (f z)⁻¹) := by
  obtain ⟨p,q,hq,h⟩ := h
  have hp : ep 0 p 0≠0 := by
    intro he
    apply hf
    rw [h.self_of_nhds]
    simp [rational,he]
  refine ⟨q,p,hp,?_⟩
  filter_upwards [h] with z hz
  rw [hz]
  simp [rational,inv_div]
lemma rf_div {f g : ℂ → ℂ} (hf : RF0 f) (hg : RF0 g) (h0 : g 0≠0) :
    RF0 (fun z => f z/g z) := by
  simpa only [div_eq_mul_inv] using rf_mul hf (rf_inv hg h0)
lemma rf_pow {f : ℂ → ℂ} (h : RF0 f) (n : ℕ) : RF0 (fun z => (f z)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact rf_const 1
  | succ n ih => simp only [pow_succ]; exact rf_mul ih h
lemma E0_ne (z : ℂ) : E 0 z≠0 := Complex.exp_ne_zero _
lemma rf_zpow_E (n : ℤ) : RF0 (fun z => E 0 z^n) := by
  cases n with
  | ofNat n => simpa [Int.ofNat_eq_natCast,zpow_natCast] using rf_pow rf_E n
  | negSucc n =>
    have hh : (fun z => E 0 z^(n+1)) 0 ≠ 0 := pow_ne_zero _ (E0_ne 0)
    simpa [zpow_negSucc] using rf_inv (rf_pow rf_E (n+1)) hh
lemma rf_exp_linear (a : ℤ) (d : ℂ) :
    RF0 (fun z => Complex.exp (Complex.I*(d+(a:ℂ)*z))) := by
  have he (z : ℂ) : Complex.exp (Complex.I*(d+(a:ℂ)*z)) =
      Complex.exp (Complex.I*d)*(E 0 z)^a := by
    rw [show Complex.I*(d+(a:ℂ)*z)=Complex.I*d+(a:ℂ)*(Complex.I*z) by ring,Complex.exp_add,
      Complex.exp_int_mul]
    simp [E]
  simp_rw [he]
  exact rf_mul (rf_const _) (rf_zpow_E a)
lemma rf_sin_linear (a : ℤ) (d : ℂ) :
    RF0 (fun z => Complex.sin (d+(a:ℂ)*z)) := by
  have he (z : ℂ) : Complex.sin (d+(a:ℂ)*z) =
    (Complex.exp (Complex.I*(-d+((-a:ℤ):ℂ)*z))-Complex.exp (Complex.I*(d+(a:ℂ)*z)))*Complex.I/2 := by
    unfold Complex.sin
    push_cast
    congr 1 <;> try congr 1 <;> ring
  simp_rw [he]
  exact rf_div (rf_mul (rf_sub (rf_exp_linear (-a) (-d)) (rf_exp_linear a d)) (rf_const _)) (rf_const _) (by norm_num)
lemma rf_cos_linear (a : ℤ) (d : ℂ) :
    RF0 (fun z => Complex.cos (d+(a:ℂ)*z)) := by
  have he (z : ℂ) : Complex.cos (d+(a:ℂ)*z) =
    (Complex.exp (Complex.I*(d+(a:ℂ)*z))+Complex.exp (Complex.I*(-d+((-a:ℤ):ℂ)*z)))/2 := by
    unfold Complex.cos
    push_cast
    congr 1 <;> try congr 1 <;> ring
  simp_rw [he]
  exact rf_div (rf_add (rf_exp_linear a d) (rf_exp_linear (-a) (-d))) (rf_const _) (by norm_num)
lemma sintheta_ne : Complex.sin theta≠0 := by
  have h : Complex.sin theta=1/2 := by
    unfold theta
    simpa only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_sin] using congrArg (fun r : ℝ => (r:ℂ)) Real.sin_pi_div_six
  rw [h]; norm_num
lemma costheta_ne : Complex.cos theta≠0 := by
  have h : Complex.cos theta=(Real.sqrt 3:ℂ)/2 := by
    unfold theta
    simpa only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_cos] using congrArg (fun r : ℝ => (r:ℂ)) Real.cos_pi_div_six
  rw [h]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (by norm_num)
lemma rf_g (a : ℤ) : RF0 (fun z => g ((a:ℂ)*z)) := by
  unfold g
  have hs := rf_sin_linear a theta
  have hc := rf_cos_linear a theta
  apply rf_div (rf_sub (rf_mul (rf_const 2) hs) (rf_const 1))
    (rf_mul (rf_mul (rf_const 2) hs) (rf_pow hc 3))
  simp only [mul_zero,add_zero]
  exact mul_ne_zero (mul_ne_zero (by norm_num) sintheta_ne) (pow_ne_zero _ costheta_ne)
lemma sinnegpi3_ne : Complex.sin (-(Real.pi:ℂ)/3)≠0 := by
  have h : Complex.sin ((Real.pi:ℂ)/3)=(Real.sqrt 3:ℂ)/2 := by
    simpa only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_sin] using congrArg (fun r : ℝ => (r:ℂ)) Real.sin_pi_div_three
  rw [neg_div,Complex.sin_neg,h]
  exact neg_ne_zero.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (by norm_num))
lemma rf_H (a : ℤ) : RF0 (fun z => H ((a:ℂ)*z)) := by
  have hs := rf_sin_linear a (-(Real.pi:ℂ)/3)
  have hc := rf_cos_linear a (-(Real.pi:ℂ)/3)
  have hh (z : ℂ) : H ((a:ℂ)*z) =
      -Complex.cos (-(Real.pi:ℂ)/3+(a:ℂ)*z)/(2*Complex.sin (-(Real.pi:ℂ)/3+(a:ℂ)*z)^3) := by
    unfold H
    rw [show (a:ℂ)*z-(Real.pi:ℂ)/3=-(Real.pi:ℂ)/3+(a:ℂ)*z by ring]
  simp_rw [hh]
  apply rf_div (rf_neg hc) (rf_mul (rf_const 2) (rf_pow hs 3))
  simp only [mul_zero,add_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ sinnegpi3_ne)
lemma rf_B : RF B := by
  apply RF0_RF
  have h1 := rf_g 4
  have h2 := rf_g (-2)
  have h3 := rf_H 4
  have h4 := rf_H 1
  unfold B
  exact rf_mul rf_id (rf_add (rf_sub (rf_sub (rf_mul (rf_const 4) (by exact_mod_cast h1))
    (rf_mul (rf_const 2) (by exact_mod_cast h2))) (rf_mul (rf_const 4) (by exact_mod_cast h3)))
    (by simpa using h4))
end
end Synge

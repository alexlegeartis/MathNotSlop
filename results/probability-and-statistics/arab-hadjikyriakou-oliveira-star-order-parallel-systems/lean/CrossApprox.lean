import Base
import Products
import Rates
open Finset StarEndpoint
open scoped BigOperators
namespace ExpStar
noncomputable section

lemma exponential_bounds {a t:ℝ} (ha:0<a) (ht:0<t) :
    a*t/(1+a*t)≤oneCDF a t ∧ oneCDF a t≤a*t := by
  have hx:0<a*t:=mul_pos ha ht
  have H:=Real.add_one_le_exp (a*t)
  have H':Real.exp (-a*t)≤(1+a*t)⁻¹:=by
    rw [neg_mul,Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (by linarith)
  unfold oneCDF
  constructor
  · have he:a*t/(1+a*t)=1-(1+a*t)⁻¹:=by field_simp [show 1+a*t≠0 by positivity]; ring
    rw [he]; linarith
  · linarith [Real.add_one_le_exp (-a*t)]
lemma small_factor_bounds {a t d:ℝ} (ha:0<a) (ht:0<t) (hd:0≤d) (hsmall:a*t≤d) :
    (1-d)*(a*t)≤oneCDF a t ∧ oneCDF a t≤a*t := by
  obtain ⟨hl,hu⟩:=exponential_bounds ha ht
  have hx:0<a*t:=mul_pos ha ht
  refine ⟨?_,hu⟩
  apply le_trans _ hl
  apply (le_div_iff₀ (by positivity : 0<1+a*t)).mpr
  have hp:(1-d)*(1+a*t)≤1:=by nlinarith [mul_nonneg hd hx.le]
  calc
    _ = ((1-d)*(1+a*t))*(a*t) :=by ring
    _ ≤ 1*(a*t) :=mul_le_mul_of_nonneg_right hp hx.le
    _ = _ :=one_mul _
lemma large_factor_bounds {a t d:ℝ} (ha:0<a) (ht:0<t) (hd:0≤d) (hlarge:1≤d*(a*t)) :
    1-d≤oneCDF a t ∧ oneCDF a t≤1 := by
  have hx:0<a*t:=mul_pos ha ht
  refine ⟨?_,(one_lt_one _ _).le⟩
  apply le_trans _ (exponential_bounds ha ht).1
  apply (le_div_iff₀ (by positivity : 0<1+a*t)).mpr
  nlinarith

def idealFactor {k:ℕ} (lam:Fin (k+1)→ℝ) (t:ℝ) (j:ℕ) (i:Fin (k+1)) : ℝ :=
  if i.val≤j then lam i*t else 1

def idealProd {k:ℕ} (lam:Fin (k+1)→ℝ) (t:ℝ) (j:ℕ) : ℝ := ∏ i,idealFactor lam t j i
lemma ideal_pos {k j:ℕ} {lam:Fin (k+1)→ℝ} (hl:PositiveRates lam) {t:ℝ} (ht:0<t) (i:Fin (k+1)) :
    0< idealFactor lam t j i:=by unfold idealFactor; split <;> positivity [hl i]
lemma idealProd_pos {k j:ℕ} {lam:Fin (k+1)→ℝ} (hl:PositiveRates lam) {t:ℝ} (ht:0<t) :
    0< idealProd lam t j:=Finset.prod_pos fun i _=>ideal_pos hl ht i

/-- Finite error certificate: each factor is between 1−1/(4n) and 1 times
its ideal value, so the complete product loses at most one quarter. -/
theorem cdf_ideal_bounds {k j:ℕ} {lam:Fin (k+1)→ℝ} (hl:PositiveRates lam) {t:ℝ} (ht:0<t)
    (hsmall:∀ i:Fin (k+1),i.val≤j →lam i*t≤1/(4*((k+1:ℕ):ℝ)))
    (hlarge:∀ i:Fin (k+1),j< i.val →1≤(1/(4*((k+1:ℕ):ℝ)))*(lam i*t)) :
    (3/4:ℝ)*idealProd lam t j≤cdf lam t ∧ cdf lam t≤ idealProd lam t j := by
  let n:=k+1
  let d:ℝ:=1/(4*(n:ℝ))
  have hd:0≤d:=by positivity
  have hb:∀ i:Fin (k+1),(1-d)*idealFactor lam t j i≤oneCDF (lam i) t ∧ oneCDF (lam i) t≤ idealFactor lam t j i := by
    intro i
    by_cases h:i.val≤j
    · rw [idealFactor,if_pos h]
      exact small_factor_bounds (hl i) ht hd (hsmall i h)
    · rw [idealFactor,if_neg h]
      simpa only [mul_one] using large_factor_bounds (hl i) ht hd (hlarge i (lt_of_not_ge h))
  let g:Fin (k+1)→ℝ:=fun i=>oneCDF (lam i) t/idealFactor lam t j i
  have hg:∀ i:Fin (k+1),1-d≤g i ∧ g i≤1:=fun i=>⟨(le_div_iff₀ (ideal_pos hl ht i)).mpr (hb i).1,
    (div_le_one (ideal_pos hl ht i)).mpr (hb i).2⟩
  have Hlo: (3/4:ℝ)≤∏ i,g i:=product_lower Finset.univ g (Nat.succ_pos k) (by simp) (fun i _=>(hg i).1)
  have Hhi:∏ i,g i≤1:=by
    simpa using (Finset.prod_le_prod (s:=Finset.univ) (f:=g) (g:=fun _=>1)
      (fun i _=>div_nonneg (one_pos (hl i) ht).le (ideal_pos hl ht i).le) (fun i _=>(hg i).2))
  have he:cdf lam t=(∏ i,g i)*idealProd lam t j:=by
    unfold cdf idealProd
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _; dsimp [g]; rw [div_mul_cancel₀ _ (ideal_pos hl ht i).ne']
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right Hlo (idealProd_pos hl ht).le,by simpa only [one_mul] using mul_le_mul_of_nonneg_right Hhi (idealProd_pos hl ht).le⟩

/-- Integer-scale time points, equivalent to the original half-power times
but avoiding real square-root exponents. -/
def timeR (T:ℝ) (j:ℕ) : ℝ := 1/T^(2*(j+1)+1)
lemma timeR_pos {T:ℝ} (hT:0<T) (j:ℕ) : 0<timeR T j:=one_div_pos.mpr (pow_pos hT _)
lemma timeR_anti {T:ℝ} (hT:1<T) : StrictAnti (timeR T) := by
  intro i j hij
  unfold timeR
  apply one_div_lt_one_div_of_lt (pow_pos (zero_lt_one.trans hT) _)
  exact pow_lt_pow_right₀ hT (by omega)
lemma theta_small {k j:ℕ} {T:ℝ} (hT:1≤T) {i:Fin (k+1)} (hi:i.val≤j) :
    thetaR k T i*timeR T j≤1/T := by
  have hp:0<T:=zero_lt_one.trans_le hT
  have H:T^(2*(i.val+1))≤T^(2*(j+1)):=pow_le_pow_right₀ hT (by omega)
  unfold thetaR timeR
  calc
    _ ≤ T^(2*(j+1))*(1/T^(2*(j+1)+1)) :=mul_le_mul_of_nonneg_right H (one_div_nonneg.mpr (pow_nonneg hp.le _))
    _ = _ :=by rw [pow_add,pow_one]; field_simp [hp.ne',pow_ne_zero _ hp.ne']
lemma theta_large {k j:ℕ} {T:ℝ} (hT:1≤T) {i:Fin (k+1)} (hi:j< i.val) :
    T≤thetaR k T i*timeR T j := by
  have hp:0<T:=zero_lt_one.trans_le hT
  have H:T^(2*(j+1)+1+1)≤T^(2*(i.val+1)):=pow_le_pow_right₀ hT (by omega)
  unfold thetaR timeR
  calc
    _ = T^(2*(j+1)+1+1)*(1/T^(2*(j+1)+1)) :=by rw [pow_add,pow_one]; field_simp [hp.ne',pow_ne_zero _ hp.ne']
    _ ≤ _ :=mul_le_mul_of_nonneg_right H (one_div_nonneg.mpr (pow_nonneg hp.le _))

/-- Any rate family trapped between half and 32 times the geometric grid
obeys the same finite ideal-product comparison at every selected time. -/
lemma grid_cdf_bounds {k j:ℕ} {T:ℝ} (hT:128*((k:ℝ)+1)≤T) {lam:Fin (k+1)→ℝ}
    (hl:PositiveRates lam) (hbd:∀ i,thetaR k T i/2≤lam i ∧ lam i≤32*thetaR k T i) :
    (3/4:ℝ)*idealProd lam (timeR T j) j≤cdf lam (timeR T j) ∧
      cdf lam (timeR T j)≤ idealProd lam (timeR T j) j := by
  have hT1:1≤T:=by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hTp:0<T:=zero_lt_one.trans_le hT1
  have ht:=timeR_pos hTp j
  refine cdf_ideal_bounds hl ht ?_ ?_
  · intro i hi
    have H:=theta_small hT1 hi
    have HH:=mul_le_mul_of_nonneg_right (hbd i).2 ht.le
    calc
      _ ≤ 32*(thetaR k T i*timeR T j) := by linarith
      _ ≤ 32*(1/T) :=mul_le_mul_of_nonneg_left H (by norm_num)
      _ ≤ 1/(4*((k+1:ℕ):ℝ)) := by
        rw [mul_one_div,div_le_div_iff₀ hTp (by positivity)]
        push_cast; linarith
  · intro i hi
    have H:=theta_large hT1 hi
    have HH:=mul_le_mul_of_nonneg_right (hbd i).1 ht.le
    have h: T/2≤lam i*timeR T j:=by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0≤1/(4*((k+1:ℕ):ℝ))))
    rw [one_div,mul_comm,←div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : 0<4*((k+1:ℕ):ℝ))).mpr
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) k]
end
end ExpStar

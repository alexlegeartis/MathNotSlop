import PairPrior

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Function
namespace Elizalde
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- The analytic exponent obtained from the exact finite code. -/
def rawExp (K:ℝ)(n m d:ℕ):ℝ:=
  2*(m:ℝ)*(1+Real.log ((n:ℝ)/(m:ℝ)))+
    (d:ℝ)*(1+Real.log ((n:ℝ)/(d:ℝ)))+
    (m:ℝ)*Real.log n+((n:ℝ)-(m:ℝ))*Real.log ((d:ℝ)+1)+
    K*d-(1/2)*(d:ℝ)*Real.log d

def reducedExp (K:ℝ)(n d:ℕ):ℝ:=
  (n:ℝ)*Real.log ((d:ℝ)+1)-(1/2)*(d:ℝ)*Real.log d+
    (d:ℝ)*(K+9+13*Real.log ((n:ℝ)/(d:ℝ)))

theorem raw_profile_bound {K:ℝ}
    (hK:∀ n d:ℕ,0<d→(n.choose (d+d):ℝ)*(Bcount d:ℝ)≤
      (n:ℝ)^(d+d)*Real.exp (K*d-(1/2)*(d:ℝ)*Real.log d))
    {n m d:ℕ} (hd:0<d) (hmn:m≤n) (hdm:d+d≤m):
    (Fintype.card (Profile n m d):ℝ)≤Real.exp (rawExp K n m d):=by
  have hm:0<m:=by omega
  have hdn:d≤n:=by omega
  have hn:0<n:=by omega
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hDp:0<(d:ℝ)+1:=by positivity
  have hcast:(Fintype.card (Profile n m d):ℝ)≤
      (n.choose m:ℝ)*(n.choose d:ℝ)*(n.choose m:ℝ)*(n.choose (d+d):ℝ)*(Bcount d:ℝ)*
          (n:ℝ)^(m-(d+d))*((d:ℝ)+1)^(n-m):=by exact_mod_cast profile_card_bound n m d
  let cm:ℝ:=n.choose m
  let cd:ℝ:=n.choose d
  let eM:ℝ:=(m:ℝ)*(1+Real.log ((n:ℝ)/(m:ℝ)))
  let eD:ℝ:=(d:ℝ)*(1+Real.log ((n:ℝ)/(d:ℝ)))
  let eP:ℝ:=K*d-(1/2)*(d:ℝ)*Real.log d
  have hcm:cm≤Real.exp eM:=choose_exp_upper hm hmn
  have hcd:cd≤Real.exp eD:=choose_exp_upper hd hdn
  have hpow:(n:ℝ)^(d+d)*(n:ℝ)^(m-(d+d))=(n:ℝ)^m:=by
    rw [←pow_add,Nat.add_sub_of_le hdm]
  have hnpow:(n:ℝ)^m=Real.exp ((m:ℝ)*Real.log n):=by rw [Real.exp_nat_mul,Real.exp_log hnR]
  have hdpow:((d:ℝ)+1)^(n-m)=Real.exp (((n:ℝ)-(m:ℝ))*Real.log ((d:ℝ)+1)):=by
    rw [←Nat.cast_sub hmn,Real.exp_nat_mul,Real.exp_log hDp]
  calc
    _≤_:=hcast
    _=cm*cm*cd*((n.choose (d+d):ℝ)*(Bcount d:ℝ))*(n:ℝ)^(m-(d+d))*((d:ℝ)+1)^(n-m):=by dsimp [cm,cd]; ring
    _≤cm*cm*cd*((n:ℝ)^(d+d)*Real.exp eP)*(n:ℝ)^(m-(d+d))*((d:ℝ)+1)^(n-m):=by
      have h:=hK n d hd
      gcongr
    _=cm*cm*cd*((n:ℝ)^(d+d)*(n:ℝ)^(m-(d+d)))*((d:ℝ)+1)^(n-m)*Real.exp eP:=by ring
    _=cm*cm*cd*(n:ℝ)^m*((d:ℝ)+1)^(n-m)*Real.exp eP:=by rw [hpow]
    _≤Real.exp eM*Real.exp eM*Real.exp eD*(n:ℝ)^m*((d:ℝ)+1)^(n-m)*Real.exp eP:=by
      have hcm0:0≤cm:=Nat.cast_nonneg _
      have hcd0:0≤cd:=Nat.cast_nonneg _
      gcongr
    _=Real.exp (rawExp K n m d):=by
      rw [hnpow,hdpow]
      simp only [←Real.exp_add]
      congr 1
      dsimp [rawExp,eM,eD,eP]
      ring

lemma raw_le_reduced {K:ℝ}{n m d:ℕ} (hd:0<d) (hmn:m≤n) (hdm:d+d≤m) (hm4:m≤4*d):
    rawExp K n m d≤reducedExp K n d:=by
  have hm:0<m:=by omega
  have hdn:d≤n:=by omega
  have hn:0<n:=by omega
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hm4R:(m:ℝ)≤4*(d:ℝ):=by exact_mod_cast hm4
  have hdmR:(d:ℝ)≤(m:ℝ):=by exact_mod_cast (show d≤m by omega)
  have hdnR:(d:ℝ)≤(n:ℝ):=by exact_mod_cast hdn
  let t:=Real.log ((n:ℝ)/(d:ℝ))
  have ht:0≤t:=Real.log_nonneg ((one_le_div hdR).mpr hdnR)
  have h1:Real.log ((n:ℝ)/(m:ℝ))≤t:=Real.log_le_log (div_pos hnR hmR) (div_le_div_of_nonneg_left hnR.le hdR hdmR)
  have h2:2*(m:ℝ)*(1+Real.log ((n:ℝ)/(m:ℝ)))≤8*(d:ℝ)*(1+t):=by
    calc
      _≤2*(m:ℝ)*(1+t):=mul_le_mul_of_nonneg_left (add_le_add (show (1:ℝ)≤1 from le_rfl) h1) (by positivity)
      _≤_:=by nlinarith [mul_le_mul_of_nonneg_right hm4R (show 0≤1+t by positivity)]
  have h3:Real.log (n:ℝ)-Real.log ((d:ℝ)+1)≤t:=by
    rw [←Real.log_div hnR.ne' (by positivity)]
    exact Real.log_le_log (div_pos hnR (by positivity)) (div_le_div_of_nonneg_left hnR.le hdR (by linarith))
  have h4:(m:ℝ)*(Real.log (n:ℝ)-Real.log ((d:ℝ)+1))≤4*(d:ℝ)*t:=
    (mul_le_mul_of_nonneg_left h3 hmR.le).trans (mul_le_mul_of_nonneg_right hm4R ht)
  unfold rawExp reducedExp
  change _≤(n:ℝ)*Real.log ((d:ℝ)+1)-(1/2)*(d:ℝ)*Real.log d+(d:ℝ)*(K+9+13*t)
  linarith [h2,h4]

/-- If d=0, no actual ascent is possible and at most one profile word
exists. The exact code cardinal also gives this directly. -/
lemma profile_zero_bound (n m:ℕ):Fintype.card (Profile n m 0)≤1:=by
  by_cases hm:m=0
  · subst m
    have h:=profile_card_bound n 0 0
    simp at h
    exact h.trans (by simpa using Bcount_le 0)
  · have hp:¬Possible n m 0:=by unfold Possible; omega
    simp [profile_empty hp]

#print axioms raw_profile_bound
#print axioms raw_le_reduced
end Elizalde

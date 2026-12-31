import ProfileEstimate
import LowerAsym

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Function Filter
open scoped Topology
namespace Elizalde
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- For positive arguments, entropy is bounded by -y log y ≤ 1 via
the elementary log inequality, requiring no asymptotic maximizer. -/
lemma neg_mul_log_le_one {y:ℝ}(hy:0<y):-y*Real.log y≤1:=by
  have hh:=Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at hh
  have h:=mul_le_mul_of_nonneg_left hh hy.le
  have he:y*y⁻¹=1:=mul_inv_cancel₀ hy.ne'
  rw [mul_sub,he,mul_one] at h
  linarith

lemma log_minus_linear {a x:ℝ}(ha:0<a)(hx:0<x):
    Real.log x-a*x≤-Real.log a-1:=by
  have hh:=Real.log_le_sub_one_of_pos (mul_pos ha hx)
  rw [Real.log_mul ha.ne' hx.ne'] at hh
  linarith

lemma small_log_penalty {e:ℝ}(he:0≤e)(he4:e≤1/4):
    -Real.log (1/2-e)≤Real.log 2+4*e:=by
  have ha:0<(1/2-e):=by linarith
  have hb:0<1-2*e:=by linarith
  have hh:=Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
  rw [Real.log_inv] at hh
  have hi:(1-2*e)⁻¹-1≤4*e:=by
    have H:(1:ℝ)≤(1+4*e)*(1-2*e):=by nlinarith [mul_nonneg he (show 0≤1/4-e by linarith)]
    have HH: (1-2*e)⁻¹≤1+4*e:=by
      rw [←one_div]; exact (div_le_iff₀ hb).mpr (by simpa [mul_comm] using H)
    linarith
  have Hlog:Real.log (1/2-e)=Real.log (1-2*e)-Real.log 2:=by
    rw [←Real.log_div hb.ne' (by norm_num : (2:ℝ)≠0)]
    congr 1
    ring
  rw [Hlog]
  linarith

/-- One global optimization; the coefficient perturbation accounts
for every possible d, including d much larger or smaller than n/log n. -/
theorem reduced_exp_bound {K:ℝ}(hK:0≤K){n d:ℕ}(hn:0<n)(hd:0<d)
    (hL:4≤Real.log (n:ℝ)) (hD:1≤Real.log (Real.log (n:ℝ)))
    (hsq:Real.log (n:ℝ)^2≤(n:ℝ))
    (he4:(K+9+(27/2)*Real.log (Real.log (n:ℝ)))/Real.log (n:ℝ)≤1/4):
    reducedExp K n d≤baseTerm n+(4*(K+9)+68)*errTerm n:=by
  let L:=Real.log (n:ℝ)
  let D:=Real.log L
  let e:ℝ:=(K+9+(27/2)*D)/L
  let x:ℝ:=((d:ℝ)+1)*L/(n:ℝ)
  let y:ℝ:=(d:ℝ)*L/(n:ℝ)
  let a:ℝ:=1/2-e
  have hLp:0<L:=by linarith
  have hDp:0<D:=by linarith
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hx:0<x:=by positivity
  have hy:0<y:=by positivity
  have he:0≤e:=by positivity
  have he':e≤1/4:=he4
  have ha:0<a:=by dsimp [a]; linarith
  have ha2:a≤1/2:=by dsimp [a]; linarith
  have hlogx:Real.log ((d:ℝ)+1)=L-D+Real.log x:=by
    dsimp [x,D,L]
    rw [Real.log_div (mul_ne_zero (by positivity) hLp.ne') hnR.ne',
      Real.log_mul (by positivity) hLp.ne']
    ring
  have hlogy:Real.log ((n:ℝ)/(d:ℝ))=D-Real.log y:=by
    dsimp [y,D,L]
    rw [Real.log_div hnR.ne' hdR.ne',Real.log_div (mul_ne_zero hdR.ne' hLp.ne') hnR.ne',
      Real.log_mul hdR.ne' hLp.ne']
    ring
  have hlogd:Real.log (d:ℝ)=L-Real.log ((n:ℝ)/(d:ℝ)):=by
    rw [Real.log_div hnR.ne' hdR.ne']
    dsimp [L]
    ring
  have hnx:(n:ℝ)*x=(d:ℝ)*L+L:=by dsimp [x]; field_simp [hnR.ne'] <;> ring
  have hny:((n:ℝ)/L)*y=d:=by dsimp [y]; field_simp [hLp.ne',hnR.ne']
  have hne:L*e=K+9+(27/2)*D:=by dsimp [e]; field_simp [hLp.ne']
  have heq:reducedExp K n d=
      (n:ℝ)*(L-D)+(n:ℝ)*(Real.log x-a*x)+a*L+
        (27/2)*((n:ℝ)/L)*(-y*Real.log y):=by
    unfold reducedExp
    rw [hlogx,hlogd,hlogy]
    have hdy:((n:ℝ)/L)*y*Real.log y=(d:ℝ)*Real.log y:=by rw [hny]
    have hax:(n:ℝ)*(a*x)=a*((d:ℝ)*L+L):=by rw [←hnx]; ring
    have hae:a*L=(1/2)*L-(K+9+(27/2)*D):=by
      dsimp [a]
      nlinarith
    -- Expand only a few products, using the checked variable identities.
    calc
      _=(n:ℝ)*(L-D)+(n:ℝ)*Real.log x-a*((d:ℝ)*L)+(27/2)*(-(d:ℝ)*Real.log y):=by
        rw [show a*((d:ℝ)*L)=(d:ℝ)*(a*L) by ring,hae]
        ring
      _=_:=by
        rw [show (n:ℝ)*(Real.log x-a*x)=(n:ℝ)*Real.log x-(n:ℝ)*(a*x) by ring,hax]
        have E:(27/2)*((n:ℝ)/L)*(-y*Real.log y)=(27/2)*(-(d:ℝ)*Real.log y):=by
          rw [←hny]
          ring
        rw [E]
        ring
  have hmax:=log_minus_linear ha hx
  have hpen:=small_log_penalty he he'
  have hentropy:=neg_mul_log_le_one hy
  have h1:(n:ℝ)*(Real.log x-a*x)≤(n:ℝ)*(Real.log 2+4*e-1):=
    mul_le_mul_of_nonneg_left (hmax.trans (sub_le_sub_right hpen 1)) hnR.le
  have h2:a*L≤(1/2)*L:=mul_le_mul_of_nonneg_right ha2 hLp.le
  have h3:(27/2)*((n:ℝ)/L)*(-y*Real.log y)≤(27/2)*((n:ℝ)/L):=by
    simpa using mul_le_mul_of_nonneg_left hentropy (show 0≤(27/2)*((n:ℝ)/L) from by positivity)
  have hE:reducedExp K n d≤baseTerm n+4*(n:ℝ)*e+(1/2)*L+(27/2)*((n:ℝ)/L):=by
    rw [heq]
    unfold baseTerm
    change _≤(n:ℝ)*L-(n:ℝ)*D+(Real.log 2-1)*(n:ℝ)+4*(n:ℝ)*e+(1/2)*L+(27/2)*((n:ℝ)/L)
    linarith [h1,h2,h3]
  have hLerr:L≤errTerm n:=by
    unfold errTerm
    change L≤(n:ℝ)*D/L
    apply (le_div_iff₀ hLp).mpr
    nlinarith
  have hnerr:(n:ℝ)/L≤errTerm n:=by
    unfold errTerm
    change _≤(n:ℝ)*D/L
    apply div_le_div_of_nonneg_right _ hLp.le
    nlinarith
  have heerr:4*(n:ℝ)*e≤(4*(K+9)+54)*errTerm n:=by
    unfold errTerm
    change 4*(n:ℝ)*((K+9+(27/2)*D)/L)≤(4*(K+9)+54)*((n:ℝ)*D/L)
    calc
      _=(4*(n:ℝ)*(K+9+(27/2)*D))/L:=by ring
      _≤((4*(K+9)+54)*(n:ℝ)*D)/L:=by
        apply div_le_div_of_nonneg_right _ hLp.le
        have hh:=mul_le_mul_of_nonneg_left hD (show 0≤4*(n:ℝ)*(K+9) from by positivity)
        nlinarith
      _=_:=by ring
  have h4: (1/2)*L≤(1/2)*errTerm n:=by linarith
  have h5:(27/2)*((n:ℝ)/L)≤(27/2)*errTerm n:=by linarith
  linarith

#print axioms reduced_exp_bound
end Elizalde

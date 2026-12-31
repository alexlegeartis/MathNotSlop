import Prior
import Mathlib.Algebra.Order.Floor.Ring

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Function Filter
open scoped Topology
namespace Elizalde
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def baseTerm (n:ℕ):ℝ:=(n:ℝ)*Real.log n-(n:ℝ)*Real.log (Real.log n)+(Real.log 2-1)*(n:ℝ)
def errTerm (n:ℕ):ℝ:=(n:ℝ)*Real.log (Real.log n)/Real.log n

lemma lower_log_bound (H:WeakPrior):
    ∃ C:ℝ,0≤C ∧ ∀ᶠ n:ℕ in atTop,baseTerm n-C*errTerm n≤Real.log (A n):=by
  obtain ⟨K,hK,hW⟩:=H
  have hlog:Tendsto (fun n:ℕ=>Real.log (n:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog:Tendsto (fun n:ℕ=>Real.log (Real.log (n:ℝ))) atTop atTop:=
    Real.tendsto_log_atTop.comp hlog
  have hsq:∀ᶠ n:ℕ in atTop,(Real.log (n:ℝ))^2≤(n:ℝ):=by
    have h:= (Real.isLittleO_pow_log_id_atTop (n:=2)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [(h.bound (by norm_num:0<(1:ℝ)))] with n hn
    change |Real.log (n:ℝ)^2|≤1*|(n:ℝ)| at hn
    rwa [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (Nat.cast_nonneg n),one_mul] at hn
  refine ⟨1+2*K,by positivity,?_⟩
  filter_upwards [hlog.eventually_ge_atTop 4,hloglog.eventually_ge_atTop 1,hsq,
    eventually_ge_atTop (1:ℕ)] with n hn hll hs hn1
  let L:=Real.log (n:ℝ)
  let x:=2*(n:ℝ)/L
  let r:ℕ:=⌊x⌋₊
  have hL:0<L:=by linarith
  have hnR:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hx:0≤x:=by positivity
  have hrle:(r:ℝ)≤x:=Nat.floor_le hx
  have hrgt:x<(r:ℝ)+1:=Nat.lt_floor_add_one x
  have hnL:(n:ℝ)/L≥1:=by
    apply (le_div_iff₀ hL).mpr
    nlinarith
  have hrlower:(n:ℝ)/L≤(r:ℝ):=by
    change 2*(n:ℝ)/L<(r:ℝ)+1 at hrgt
    rw [mul_div_assoc] at hrgt
    linarith
  have hrpos:0<(r:ℝ):=lt_of_lt_of_le zero_lt_one (hnL.trans hrlower)
  have hrtwo:2*(r:ℝ)≤(n:ℝ):=by
    have h1: x≤(n:ℝ)/2:=by
      dsimp [x]
      apply (div_le_div_iff₀ hL (by norm_num)).mpr
      nlinarith
    linarith
  have hrtwoN:r+r≤n:=by exact_mod_cast (show (r:ℝ)+r≤n by linarith)
  let s:=n-(r+r)
  have hns:r+s+r=n:=by omega
  have hsR:(s:ℝ)=(n:ℝ)-2*r:=by
    have he:(r:ℝ)+(s:ℝ)+(r:ℝ)=(n:ℝ):=by exact_mod_cast hns
    linarith
  have hlb:=lower_bound r s
  rw [hns] at hlb
  have hGpos:0<(Gcount r:ℝ):=by exact_mod_cast Gcount_pos r
  have hApos:0<(A n:ℝ):=by exact_mod_cast A_pos n
  have hp:0<(r:ℝ)+1:=by positivity
  have hcast:(Gcount r:ℝ)*((r:ℝ)+1)^s≤(A n:ℝ):=by exact_mod_cast hlb
  have hloglow:=Real.log_le_log (mul_pos hGpos (pow_pos hp s)) hcast
  rw [Real.log_mul hGpos.ne' (pow_ne_zero s hp.ne'),Real.log_pow] at hloglow
  have hG:=hW r (by exact_mod_cast hrpos)
  rw [←Gcount_eq_Wcount] at hG
  have hGlo: (3/2)*(r:ℝ)*Real.log r-K*r≤Real.log (Gcount r:ℝ):=by
    linarith [(abs_le.mp hG).1]
  have hmon:Real.log (r:ℝ)≤Real.log ((r:ℝ)+1):=Real.log_le_log hrpos (by linarith)
  have hlogbase:(n:ℝ)*Real.log r-(1/2)*(r:ℝ)*Real.log r-K*r≤Real.log (A n):=by
    have hh:=mul_le_mul_of_nonneg_left hmon (Nat.cast_nonneg s)
    calc
      _=(3/2)*(r:ℝ)*Real.log r-K*r+(s:ℝ)*Real.log r:=by rw [hsR]; ring
      _≤Real.log (Gcount r:ℝ)+(s:ℝ)*Real.log ((r:ℝ)+1):=add_le_add hGlo hh
      _≤_:=hloglow
  have hrn:(r:ℝ)≤(n:ℝ):=by linarith
  have hlogr:Real.log (r:ℝ)≤L:=Real.log_le_log hrpos hrn
  have hsmall: (1/2)*(r:ℝ)*Real.log r≤(n:ℝ):=by
    calc
      _≤(1/2)*(r:ℝ)*L:=by gcongr
      _≤(1/2)*x*L:=by gcongr
      _=_:=by dsimp [x]; field_simp [hL.ne'] <;> ring
  have hlogx:Real.log x=L-Real.log L+Real.log 2:=by
    dsimp [x]
    rw [Real.log_div (mul_ne_zero (by norm_num) hnR.ne') hL.ne',Real.log_mul (by norm_num) hnR.ne']
    ring
  have hratio:Real.log x-Real.log (r:ℝ)≤L/(n:ℝ):=by
    rw [←Real.log_div (by positivity : x≠0) hrpos.ne']
    calc
      _≤x/(r:ℝ)-1:=Real.log_le_sub_one_of_pos (by positivity)
      _≤1/(r:ℝ):=by apply (sub_le_iff_le_add).mpr; field_simp [hrpos.ne']; linarith
      _≤L/(n:ℝ):=by
        apply (div_le_div_iff₀ hrpos hnR).mpr
        have hh: (n:ℝ)≤(r:ℝ)*L:=(div_le_iff₀ hL).mp hrlower
        linarith
  have hlogrlo: (n:ℝ)*(L-Real.log L+Real.log 2)-L≤(n:ℝ)*Real.log r:=by
    have hh:=mul_le_mul_of_nonneg_left hratio hnR.le
    rw [hlogx] at hh
    have he:(n:ℝ)*(L/(n:ℝ))=L:=by field_simp
    rw [he] at hh
    nlinarith
  have hKL:K*(r:ℝ)≤2*K*(n:ℝ)/L:=by
    have hh:=mul_le_mul_of_nonneg_left hrle hK
    dsimp [x] at hh
    calc
      _≤K*x:=mul_le_mul_of_nonneg_left hrle hK
      _=_:=by dsimp [x]; ring
  have hLe:L≤errTerm n:=by
    unfold errTerm
    change L≤(n:ℝ)*Real.log L/L
    apply (le_div_iff₀ hL).mpr
    nlinarith
  have hCe:2*K*(n:ℝ)/L≤2*K*errTerm n:=by
    unfold errTerm
    change 2*K*(n:ℝ)/L≤2*K*((n:ℝ)*Real.log L/L)
    have hh: (n:ℝ)/L≤(n:ℝ)*Real.log L/L:=by
      apply div_le_div_of_nonneg_right _ hL.le
      nlinarith
    calc
      _=2*K*((n:ℝ)/L):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hh (by positivity)
  unfold baseTerm
  change (n:ℝ)*L-(n:ℝ)*Real.log L+(Real.log 2-1)*(n:ℝ)-(1+2*K)*errTerm n≤_
  nlinarith

#print axioms Gcount_eq_Wcount
#print axioms lower_log_bound
end Elizalde

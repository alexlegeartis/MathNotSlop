import Analytic
import Theta

noncomputable section
open Filter Finset Set Metric
open scoped BigOperators Topology
namespace DivisorMode

def poch (l:ℝ) (k:ℕ) : ℝ := l^k/(k.factorial:ℝ)
def pois (l:ℝ) (k:ℕ) : ℝ := Real.exp (-l)*poch l k
lemma poch_pos {l:ℝ} (hl:0<l) (k:ℕ):0<poch l k:=by unfold poch; positivity
lemma pois_pos {l:ℝ} (hl:0<l) (k:ℕ):0<pois l k:=mul_pos (Real.exp_pos _) (poch_pos hl k)
lemma poch_succ {l:ℝ} (hl:0<l) (k:ℕ):poch l (k+1)=l/(k+1:ℝ)*poch l k:=by
  unfold poch; rw [pow_succ,Nat.factorial_succ]; push_cast; field_simp [show (k.factorial:ℝ)≠0 by positivity,show (k:ℝ)+1≠0 by positivity] <;> ring
lemma pois_succ {l:ℝ} (hl:0<l) (k:ℕ):pois l (k+1)=l/(k+1:ℝ)*pois l k:=by unfold pois; rw [poch_succ hl]; ring

lemma taylor_bound {H:ℂ→ℂ} (hH:Differentiable ℂ H) : ∃ C:ℝ,0≤C ∧ ∀ j,‖tc H j‖≤C/(2:ℝ)^j:=by
  obtain ⟨C,hC⟩:=(isCompact_sphere (0:ℂ) 2).exists_bound_of_continuousOn hH.continuous.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun j=>cauchy_coeff hH j (by norm_num) (fun z hz=> (hC z (by simpa [mem_sphere_iff_norm] using hz)).trans (le_max_left _ _))⟩

-- Absolute summability with a fourth-moment weight uniformly on the fixed
-- central annulus.  This uses only the elementary geometric power bound.
lemma weighted_taylor {H:ℂ→ℂ} (hH:Differentiable ℂ H) : ∃ C:ℝ,0≤C ∧ ∀ r:ℝ,0 ≤ r → r ≤ 3/2 →
    Summable (fun j:ℕ=>‖tc H j‖*r^j*((j:ℝ)+1)^4) ∧
    (∑' j:ℕ,‖tc H j‖*r^j*((j:ℝ)+1)^4)≤C := by
  obtain ⟨D,hD,hb⟩:=taylor_bound hH
  let g:=fun j:ℕ=>((j:ℝ)+1)^4*(3/4:ℝ)^j
  have hg:Summable g:=by
    have H:=summable_pow_mul_geometric_of_norm_lt_one 4 (r:=(3/4:ℝ)) (by norm_num)
    have HH:=((summable_nat_add_iff 1).2 H).mul_right (4/3:ℝ)
    apply HH.congr; intro n; unfold g; rw [pow_succ (3/4:ℝ) n]; push_cast; ring
  refine ⟨D*(∑'j,g j),mul_nonneg hD (tsum_nonneg (fun _=>by unfold g;positivity)),?_⟩
  intro r hr0 hr1
  have hh (j:ℕ):‖tc H j‖*r^j*((j:ℝ)+1)^4≤D*g j:=by
    calc
      _≤(D/(2:ℝ)^j)*((3/2:ℝ)^j)*((j:ℝ)+1)^4:=by
        gcongr; exact hb j
      _=D*g j:=by
        unfold g
        calc
          _=D*((3/2:ℝ)^j/(2:ℝ)^j)*((j:ℝ)+1)^4:=by ring
          _=_:=by rw [←div_pow]; norm_num; ring
  have Hs:=Summable.of_nonneg_of_le (fun j=>by positivity) hh (hg.mul_left D)
  exact ⟨Hs,(Hs.tsum_le_tsum hh (hg.mul_left D)).trans_eq (hg.tsum_mul_left D)⟩

lemma normalized_coefficient (H:ℂ→ℂ) (hH:Differentiable ℂ H) {l:ℝ} (hl:0<l) {k:ℕ} (hk:0<k) :
    tc (fun z=>H z*Complex.exp ((l:ℂ)*z)) k/(poch l k:ℂ)=
      ∑' j:ℕ,tc H j*(((k:ℝ)/l)^j*theta k j:ℝ) := by
  have hE:Differentiable ℂ (fun z=>Complex.exp ((l:ℂ)*z)):=by fun_prop
  rw [tc_mul hH hE,tsum_eq_sum (s:=range (k+1)) (fun j hj=>by
    have hlt:k<j:=by simpa [not_lt] using hj
    simp [theta_zero_of_lt hlt]),Finset.sum_div]
  apply sum_congr rfl; intro j hj
  rw [tc_exp]
  have hjk:j≤k:=by have:=mem_range.mp hj;omega
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have he:((k:ℝ)/l)^j*theta k j=(k.descFactorial j:ℝ)/l^j:=by
    unfold theta; rw [div_pow]; field_simp [hkR.ne',hl.ne']
  rw [he]; unfold poch; push_cast
  have hlC:(l:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hl.ne'
  have hpn:(l:ℂ)^(k-j)≠0:=pow_ne_zero _ hlC
  have hjf:((k-j).factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkf:(k.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf:((k-j).factorial:ℂ)*(k.descFactorial j:ℂ)=(k.factorial:ℂ):=by exact_mod_cast Nat.factorial_mul_descFactorial hjk
  rw [show (l:ℂ)^k=(l:ℂ)^(k-j)*(l:ℂ)^j by rw [←pow_add,Nat.sub_add_cancel hjk]]
  field_simp [hlC,hpn,hjf,hkf]
  rw [←hf]; ring

lemma tc_second_shift (H:ℂ→ℂ) (j:ℕ): tc (deriv (deriv H)) j = tc H (j+2)*((j+2:ℕ):ℂ)*((j+1:ℕ):ℂ):=by
  unfold tc
  have hh:iteratedDeriv (j+2) H=iteratedDeriv j (deriv (deriv H)):=by rw [show j+2=(j+1)+1 by omega,iteratedDeriv_succ',iteratedDeriv_succ']
  rw [hh,Nat.factorial_succ (j+1),Nat.factorial_succ j]; push_cast
  have hf:(j.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1:(j:ℂ)+1≠0:=by exact_mod_cast (show j+1≠0 by omega)
  have h2:(j:ℂ)+2≠0:=by exact_mod_cast (show j+2≠0 by omega)
  field_simp [hf,h1,h2,show 2+(j:ℂ)≠0 by rw [add_comm];exact h2] <;> ring
  rw [show 2+(j:ℂ)=(j:ℂ)+2 by ring]; field_simp [h2] <;> ring

lemma second_taylor {H:ℂ→ℂ} (hH:Differentiable ℂ H) (r:ℂ) :
    HasSum (fun j:ℕ=>tc H j*r^j*(j:ℂ)*((j:ℂ)-1)) (r^2*deriv (deriv H) r) := by
  let g:=fun j:ℕ=>tc H j*r^j*(j:ℂ)*((j:ℂ)-1)
  have Hs := (entire_taylor hH.deriv.deriv r).mul_left (r^2)
  have he: (fun j:ℕ=>r^2*(tc (deriv (deriv H)) j*r^j))=(fun j=>g (j+2)):=by
    funext j; rw [tc_second_shift]; unfold g; push_cast; rw [pow_add]; ring
  rw [he] at Hs
  have hg:Summable g:=(summable_nat_add_iff 2).mp Hs.summable
  have Hsum := hg.sum_add_tsum_nat_add 2
  have h0:g 0=0:=by simp [g]
  have h1:g 1=0:=by simp [g]
  norm_num [Finset.sum_range_succ,h0,h1] at Hsum
  have ht:(∑' j,g j)=r^2*deriv (deriv H) r:=by rw [←Hsum,Hs.tsum_eq]
  exact ht ▸ hg.hasSum

lemma central_expansion (H:ℂ→ℂ) (hH:Differentiable ℂ H) : ∃ C:ℝ,0≤C ∧ ∀ l:ℝ,0 < l → ∀ k:ℕ, 0 < k →
    (1/2:ℝ) ≤ (k:ℝ)/l → (k:ℝ)/l ≤ 3/2 →
    ‖tc (fun z=>H z*Complex.exp ((l:ℂ)*z)) k/(poch l k:ℂ)-
      (H ((k:ℝ)/l:ℝ)-((k:ℝ)/l:ℝ)*deriv (deriv H) ((k:ℝ)/l:ℝ)/(2*(l:ℂ)))‖≤C/l^2:=by
  obtain ⟨D,hD,Hw⟩:=weighted_taylor hH
  refine ⟨D,hD,?_⟩; intro l hl k hk hlo hhi
  let r:ℝ:=(k:ℝ)/l
  have hr0:0<r:=div_pos (by exact_mod_cast hk) hl
  obtain ⟨hsw,hsbound⟩:=Hw r hr0.le hhi
  let g:=fun j:ℕ=>tc H j*(r:ℂ)^j
  have hsg:Summable g:=(entire_taylor hH (r:ℂ)).summable
  have hsg₂:Summable (fun j:ℕ=>g j*(j:ℂ)*((j:ℂ)-1)) :=(second_taylor hH (r:ℂ)).summable
  have ht:Summable (fun j:ℕ=>g j*theta k j):=summable_of_ne_finset_zero (s:=range (k+1)) (fun j hj=>by simp [theta_zero_of_lt (by simpa [not_lt] using hj : k<j)])
  have htri:Summable (fun j:ℕ=>g j*(1-(triangular k j:ℂ))):=by
    have H := hsg.sub (hsg₂.div_const (2*(k:ℂ)))
    apply H.congr; intro j; unfold triangular; push_cast; ring
  have herror:Summable (fun j:ℕ=>g j*((theta k j:ℂ)-(1-(triangular k j:ℂ)))) := by
    apply (ht.sub htri).congr; intro j; ring
  have hnorm (j:ℕ):‖g j*((theta k j:ℂ)-(1-(triangular k j:ℂ)))‖≤
      (‖tc H j‖*r^j*((j:ℝ)+1)^4)/(8*(k:ℝ)^2):=by
    unfold g; rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0]
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    calc
      _≤(‖tc H j‖*r^j)*((j:ℝ)^4/(8*(k:ℝ)^2)):=mul_le_mul_of_nonneg_left (theta_quad_bound hk j) (by positivity)
      _≤_:=by
        rw [←mul_div_assoc]; apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤(j:ℝ)) (by linarith : (j:ℝ)≤(j:ℝ)+1) 4) (by positivity)
  have Harr := (norm_tsum_le_tsum_norm herror.norm).trans (herror.norm.tsum_le_tsum hnorm (hsw.div_const _))
  rw [tsum_div_const] at Harr
  have HB : (∑' j,g j*(1-(triangular k j:ℂ)))=H (r:ℂ) - (r:ℂ)^2*deriv (deriv H) r/(2*(k:ℂ)):=by
    have he (j:ℕ):g j*(1-(triangular k j:ℂ))=g j-(g j*(j:ℂ)*((j:ℂ)-1))/(2*(k:ℂ)):=by unfold triangular; push_cast; ring
    simp_rw [he]; rw [hsg.tsum_sub (hsg₂.div_const _),tsum_div_const]
    rw [(entire_taylor hH (r:ℂ)).tsum_eq,(second_taylor hH (r:ℂ)).tsum_eq]
  have HE : (∑' j,g j*((theta k j:ℂ)-(1-(triangular k j:ℂ)))) =
      (∑' j,g j*theta k j)-(∑' j,g j*(1-(triangular k j:ℂ))) := by
    rw [show (fun j:ℕ=>g j*((theta k j:ℂ)-(1-(triangular k j:ℂ)))) = (fun j=>g j*theta k j-g j*(1-(triangular k j:ℂ))) from funext (fun j=>by ring)]; exact ht.tsum_sub htri
  rw [HE,HB] at Harr
  have HK: (∑' j,g j*theta k j)=tc (fun z=>H z*Complex.exp ((l:ℂ)*z)) k/(poch l k:ℂ):=by
    rw [normalized_coefficient H hH hl hk]; unfold g r; simp [mul_assoc]
  rw [HK] at Harr
  have hrid:(r:ℂ)^2/(2*(k:ℂ))=(r:ℂ)/(2*(l:ℂ)):=by
    unfold r; push_cast; field_simp [show (k:ℂ)≠0 by exact_mod_cast hk.ne',show (l:ℂ)≠0 by exact_mod_cast hl.ne'] <;> ring
  have hrid':(r:ℂ)^2*deriv (deriv H) r/(2*(k:ℂ))=(r:ℂ)*deriv (deriv H) r/(2*(l:ℂ)):=by
    rw [mul_div_right_comm,hrid]; ring
  rw [hrid'] at Harr
  refine Harr.trans ((div_le_div_of_nonneg_right hsbound (by positivity)).trans ?_)
  have hkl:l/2≤(k:ℝ):=by have := (le_div_iff₀ hl).mp hlo; linarith
  apply div_le_div_of_nonneg_left hD (by positivity)
  have H := pow_le_pow_left₀ (show 0≤l/2 by positivity) hkl 2
  nlinarith
end DivisorMode

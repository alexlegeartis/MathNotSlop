import Concentration

set_option autoImplicit false
set_option maxHeartbeats 150000
noncomputable section
open scoped ENNReal BigOperators
namespace Branching

lemma ind_equiv {α β:Type*} {P:α→Prop} {Q:β→Prop} {x:α} {y:β} (h:P x↔Q y):
    ind P x=ind Q y:=by
  by_cases hp:P x
  · rw [ind_true hp,ind_true (h.mp hp)]
  · rw [ind_false hp,ind_false (fun hq=>hp (h.mpr hq))]

def geom (R:E):E:=∑' n:ℕ,(R⁻¹)^n

lemma geom_finite {R:E} (hR:1<R):geom R≠⊤:=
  (tsum_geometric_lt_top.mpr (ENNReal.inv_lt_one.mpr hR)).ne

lemma geom_rec (R:E):geom R=1+R⁻¹*geom R:=by
  unfold geom
  nth_rw 1 [tsum_eq_zero_add' ENNReal.summable]
  simp only [pow_zero,pow_succ']
  rw [ENNReal.tsum_mul_left]

lemma inv_pow_product {R:E} (hR0:R≠0) (hRt:R≠⊤) (n:ℕ):
    (R⁻¹)^n*R^n=1:=by
  rw [←mul_pow,ENNReal.inv_mul_cancel hR0 hRt,one_pow]

lemma geom_prefix {R:E} (hR:1<R) (hRt:R≠⊤) (J:ℕ):
    (∑ j∈Finset.range J,R^(j+1))≤R^J*geom R:=by
  have hR0:R≠0:=ne_of_gt (lt_trans zero_lt_one hR)
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    refine (add_le_add ih le_rfl).trans_eq ?_
    have he:R^(J+1)*R⁻¹=R^J:=by
      rw [pow_succ,mul_assoc,ENNReal.mul_inv_cancel hR0 hRt,mul_one]
    calc
      R^J*geom R+R^(J+1)=R^(J+1)+R^(J+1)*(R⁻¹*geom R):=by rw [←mul_assoc,he,add_comm]
      _=R^(J+1)*(1+R⁻¹*geom R):=by rw [mul_add,mul_one]
      _=R^(J+1)*geom R:=by rw [←geom_rec R]

lemma cutoff_index {r x:ℝ} (hr:1<r) :
    ∃ J:ℕ,x≤r^J ∧ (∀ j<J,r^j<x) ∧ ∀ j≥J,x≤r^j:=by
  have he:∃ J:ℕ,x≤r^J:=
    let ⟨J,hJ⟩:=pow_unbounded_of_one_lt x hr
    ⟨J,hJ.le⟩
  let J:=Nat.find he
  have hJ:x≤r^J:=Nat.find_spec he
  exact ⟨J,hJ,fun _ hj=>lt_of_not_ge (Nat.find_min he hj),
    fun _ hj=>hJ.trans (pow_le_pow_right₀ hr.le hj)⟩

/-- First elementary pointwise geometric majorant. The exact coefficient
R*geom R equals r²/(r−1), and is finite for r>1. -/
theorem point_tail {r x:ℝ} (hr:1<r) (hx:0≤x):
    (∑' j:ℕ,(ENNReal.ofReal r)^(j+1)*ind (fun j=>r^j<x) j)≤
      (ENNReal.ofReal r*geom (ENNReal.ofReal r))*ENNReal.ofReal x:=by
  let R:=ENNReal.ofReal r
  have hR:1<R:=by rw [←ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hr)).mpr hr
  have hRt:R≠⊤:=ENNReal.ofReal_ne_top
  obtain ⟨J,hJ,hbelow,habove⟩:=cutoff_index (x:=x) hr
  have hsum:(∑' j:ℕ,R^(j+1)*ind (fun j=>r^j<x) j)=∑ j∈Finset.range J,R^(j+1):=by
    rw [tsum_eq_sum (s:=Finset.range J)]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [ind_true (P:=fun j=>r^j<x) (hbelow j (Finset.mem_range.mp hj)),mul_one]
    · intro j hj
      have hj':J≤j:=Nat.le_of_not_gt (fun h=>hj (Finset.mem_range.mpr h))
      rw [ind_false (P:=fun j=>r^j<x) (not_lt_of_ge (habove j hj')),mul_zero]
  change (∑' j:ℕ,R^(j+1)*ind (fun j=>r^j<x) j)≤(R*geom R)*ENNReal.ofReal x
  rw [hsum]
  by_cases hJ0:J=0
  · simp [hJ0]
  · have hj:J-1<J:=by omega
    have he:R^(J-1)≤ENNReal.ofReal x:=by
      rw [←ENNReal.ofReal_pow (lt_trans zero_lt_one hr).le]
      exact ENNReal.ofReal_le_ofReal (hbelow (J-1) hj).le
    have hp:R^J=R*R^(J-1):=by
      have hh:J=(J-1)+1:=by omega
      conv_lhs => rw [hh,pow_succ']
    calc
      _≤R^J*geom R:=geom_prefix hR hRt J
      _≤(R*ENNReal.ofReal x)*geom R:=by rw [hp]; exact mul_le_mul' (mul_le_mul' le_rfl he) le_rfl
      _=_:=by ac_rfl

lemma tsum_zero_prefix (f:ℕ→E) (J:ℕ) (h:∀ j<J,f j=0):
    (∑' j,f j)=∑' j,f (j+J):=by
  induction J generalizing f with
  | zero => simp
  | succ J ih =>
    have hz:f 0=0:=h 0 (Nat.succ_pos _)
    have he:(∑' j,f j)=f 0+∑' j,f (j+1):=
      tsum_eq_zero_add' ENNReal.summable
    rw [hz,zero_add] at he
    have hh:∀ j<J,(fun n=>f (n+1)) j=0:=fun j hj=>h (j+1) (Nat.succ_lt_succ hj)
    calc
      _=∑' j,f (j+1):=he
      _=∑' j,f ((j+J)+1):=ih (fun n=>f (n+1)) hh
      _=_:=by simp [Nat.add_assoc]

lemma tail_term_bound {R v:E} (hR0:R≠0) (hRt:R≠⊤) {J:ℕ} (hv:v≤R^J) (j:ℕ):
    (R⁻¹)^(j+J)*v^2≤(R⁻¹)^j*v:=by
  have hc:(R⁻¹)^J*v≤1:=
    (mul_le_mul' le_rfl hv).trans_eq (inv_pow_product hR0 hRt J)
  rw [pow_add,pow_two]
  calc
    _=(R⁻¹)^j*(((R⁻¹)^J*v)*v):=by ac_rfl
    _≤(R⁻¹)^j*(1*v):=mul_le_mul' le_rfl (mul_le_mul' hc le_rfl)
    _=_:=by rw [one_mul]

lemma point_trunc_abstract {R v:E} (hR0:R≠0) (hRt:R≠⊤) {J:ℕ} (hv:v≤R^J)
    (P:ℕ→Prop) (hbelow:∀ j<J,¬P j) (habove:∀ j≥J,P j):
    (∑' j:ℕ,(R⁻¹)^j*(v^2*ind P j))≤geom R*v:=by
  let f:ℕ→E:=fun j=>(R⁻¹)^j*(v^2*ind P j)
  have hz:∀ j<J,f j=0:=by
    intro j hj
    simp [f,ind_false (hbelow j hj)]
  have he:=tsum_zero_prefix f J hz
  change (∑' j,f j)≤geom R*v
  calc
    _ = ∑' j,f (j+J):=he
    _ ≤ ∑' j:ℕ,(R⁻¹)^j*v:=by
      apply ENNReal.tsum_le_tsum
      intro j
      have hp:P (j+J):=habove _ (Nat.le_add_left J j)
      simp only [f,ind_true hp,mul_one]
      exact tail_term_bound hR0 hRt hv j
    _ = _:=by unfold geom; rw [ENNReal.tsum_mul_right]

/-- Second pointwise geometric majorant. After the first qualifying
cutoff J, use v≤R^J and the reciprocal geometric series. -/
theorem point_trunc {r x:ℝ} (hr:1<r) (hx:0≤x):
    (∑' j:ℕ,((ENNReal.ofReal r)⁻¹)^j*((ENNReal.ofReal x)^2*ind (fun j=>x≤r^j) j))≤
      geom (ENNReal.ofReal r)*ENNReal.ofReal x:=by
  let R:=ENNReal.ofReal r
  let v:=ENNReal.ofReal x
  have hR:1<R:=by rw [←ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hr)).mpr hr
  have hRt:R≠⊤:=ENNReal.ofReal_ne_top
  have hR0:R≠0:=ne_of_gt (lt_trans zero_lt_one hR)
  obtain ⟨J,hJ,hbelow,habove⟩:=cutoff_index (x:=x) hr
  have hv:v≤R^J:=by
    rw [←ENNReal.ofReal_pow (lt_trans zero_lt_one hr).le]
    exact ENNReal.ofReal_le_ofReal hJ
  exact point_trunc_abstract hR0 hRt hv (fun j=>x≤r^j)
    (fun j hj=>not_le_of_gt (hbelow j hj)) habove

#print axioms point_tail
#print axioms point_trunc
end Branching

import Geo

set_option autoImplicit false
set_option maxHeartbeats 150000
noncomputable section
open scoped ENNReal BigOperators
namespace Branching

/-- Uniform g(k) over a multiplicative interval from the exact row
truncation estimate. -/
def firstEnv (A:Offspring) (r:ℝ) (j:ℕ):E:=
  (ENNReal.ofReal r)^(j+1)*tailMass A r j
def secondEnv (A:Offspring) (r:ℝ) (j:ℕ):E:=
  ((ENNReal.ofReal r)⁻¹)^j*clippedMoment A r j
def coeff (ε:ℝ):E:=ENNReal.ofReal (4/ε^2)

lemma interval_row_bound (A:Offspring) (H:IIDFacts A) {r ε:ℝ} (hr:1<r) (hε:0<ε)
    {j k:ℕ} (hI:Interval r j k) (hμ:|muCut A r j|≤ε/2):
    g A ε k≤firstEnv A r j+coeff ε*secondEnv A r j:=by
  have hk:=interval_pos hr hI
  have hfirst:(k:E)≤(ENNReal.ofReal r)^(j+1):=by
    rw [←ENNReal.ofReal_pow (lt_trans zero_lt_one hr).le]
    exact (ENNReal.natCast_le_ofReal (Nat.ne_of_gt hk)).mpr hI.2.le
  have hsecond:ENNReal.ofReal (4/(ε^2*(k:ℝ)))≤coeff ε*((ENNReal.ofReal r)⁻¹)^j:=by
    have hrj:0<r^j:=pow_pos (lt_trans zero_lt_one hr) j
    have hc:0≤4/ε^2:=by positivity
    have hm:4/(ε^2*(k:ℝ))≤(4/ε^2)*(r^j)⁻¹:=by
      rw [←div_div]
      have hh:=div_le_div_of_nonneg_left hc hrj hI.1
      simpa [div_eq_mul_inv] using hh
    refine (ENNReal.ofReal_le_ofReal hm).trans_eq ?_
    rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_inv_of_pos hrj,
      ENNReal.ofReal_pow (lt_trans zero_lt_one hr).le,ENNReal.inv_pow]
    rfl
  have hmain:=row_cut_bound A H hr hε j k hk hμ
  refine hmain.trans ?_
  unfold firstEnv secondEnv
  rw [←mul_assoc]
  exact add_le_add (mul_le_mul' hfirst le_rfl) (mul_le_mul' hsecond le_rfl)

lemma firstEnv_summable (A:Offspring) {r:ℝ} (hr:1<r):
    (∑' j:ℕ,firstEnv A r j)≠⊤:=by
  let R:=ENNReal.ofReal r
  have hR:1<R:=by rw [←ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hr)).mpr hr
  have hh:(∑' j,firstEnv A r j)≤(R*geom R)*absMoment A:=by
    calc
      _ = ∑' j:ℕ,∑' n:ℕ,A.p n*(R^(j+1)*ind (fun n=>r^j<V A n) n):=by
        apply tsum_congr; intro j
        unfold firstEnv tailMass
        rw [←ENNReal.tsum_mul_left]
        congr 1; funext n
        change R^(j+1)*(A.p n*ind (fun n=>r^j<V A n) n)=_
        ac_rfl
      _ = ∑' n:ℕ,A.p n*(∑' j:ℕ,R^(j+1)*ind (fun j=>r^j<V A n) j):=by
        rw [ENNReal.tsum_comm]
        simp_rw [←ENNReal.tsum_mul_left]
        apply tsum_congr
        intro n
        apply tsum_congr
        intro j
        congr 2
      _ ≤ ∑' n:ℕ,A.p n*((R*geom R)*ENNReal.ofReal (V A n)):=
        ENNReal.tsum_le_tsum (fun n=>mul_le_mul' le_rfl (point_tail hr (abs_nonneg _)))
      _ =_:=by
        unfold absMoment
        rw [←ENNReal.tsum_mul_left]
        congr 1; funext n; ac_rfl
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (geom_finite hR)) (absMoment_finite A)) hh

lemma secondEnv_summable (A:Offspring) {r:ℝ} (hr:1<r):
    (∑' j:ℕ,secondEnv A r j)≠⊤:=by
  let R:=ENNReal.ofReal r
  have hR:1<R:=by rw [←ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hr)).mpr hr
  have hh:(∑' j,secondEnv A r j)≤geom R*absMoment A:=by
    calc
      _ = ∑' j:ℕ,∑' n:ℕ,A.p n*(R⁻¹^j*(ENNReal.ofReal (V A n)^2*ind (fun n=>V A n≤r^j) n)):=by
        apply tsum_congr; intro j
        unfold secondEnv clippedMoment
        rw [←ENNReal.tsum_mul_left]
        congr 1; funext n
        change R⁻¹^j*(A.p n*(ENNReal.ofReal (V A n)^2*ind (fun n=>V A n≤r^j) n))=_
        ac_rfl
      _ = ∑' n:ℕ,A.p n*(∑' j:ℕ,R⁻¹^j*(ENNReal.ofReal (V A n)^2*ind (fun j=>V A n≤r^j) j)):=by
        rw [ENNReal.tsum_comm]
        simp_rw [←ENNReal.tsum_mul_left]
        apply tsum_congr
        intro n
        apply tsum_congr
        intro j
        congr 2
      _ ≤ ∑' n:ℕ,A.p n*(geom R*ENNReal.ofReal (V A n)):=
        ENNReal.tsum_le_tsum (fun n=>mul_le_mul' le_rfl (point_trunc hr (abs_nonneg _)))
      _ =_:=by
        unfold absMoment
        rw [←ENNReal.tsum_mul_left]
        congr 1; funext n; ac_rfl
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (geom_finite hR) (absMoment_finite A)) hh

/-- Finite-mean summable envelope over every multiplicative interval,
including early intervals, where the probability bound one is used. -/
theorem summable_envelope (A:Offspring) (H:IIDFacts A) {r ε:ℝ} (hr:1<r) (hε:0<ε):
    ∃ e:ℕ→E,(∑' j,e j)≠⊤ ∧ ∀ j k,Interval r j k→g A ε k≤e j:=by
  obtain ⟨J,hJ⟩:=cut_mean_small A hr hε
  let e:ℕ→E:=fun j=>ind (fun j=>j<J) j+firstEnv A r j+coeff ε*secondEnv A r j
  refine ⟨e,?_,?_⟩
  · have hfin:(∑' j:ℕ,ind (fun j=>j<J) j)≠⊤:=by
      rw [tsum_eq_sum (s:=Finset.range J)]
      · apply ENNReal.sum_ne_top.mpr
        intro j hj
        exact ne_top_of_le_ne_top (by simp) (ind_le_one (fun j=>j<J) j)
      · intro j hj
        exact ind_false (P:=fun j=>j<J) (fun h=>hj (Finset.mem_range.mpr h))
    unfold e
    rw [ENNReal.tsum_add,ENNReal.tsum_add,ENNReal.tsum_mul_left]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin,firstEnv_summable A hr⟩,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (secondEnv_summable A hr)⟩
  · intro j k hI
    by_cases hj:j<J
    · unfold e
      rw [ind_true (P:=fun j=>j<J) hj]
      exact (rowProb_le_one A k _).trans (le_self_add.trans le_self_add)
    · have h:= interval_row_bound A H hr hε hI (hJ j (Nat.le_of_not_gt hj))
      unfold e
      rw [ind_false (P:=fun j=>j<J) hj,zero_add]
      exact h

#print axioms point_tail
#print axioms point_trunc
#print axioms summable_envelope
end Branching

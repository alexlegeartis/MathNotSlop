import Envelope

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open scoped ENNReal BigOperators
namespace Branching

def markKernel (A:Offspring) (ε:ℝ):Kernel:=rowKernel A (BadRow A ε)

lemma mark_reward (A:Offspring) (ε:ℝ) (k:ℕ):
    applyK (markKernel A ε) (const 1) k=g A ε k:=by
  unfold markKernel g
  rw [rowKernel_eval]
  simp [const,rowProb]

/-- Expected marked deviations and growth escape for the actual
reproduction transition law. Uniform in time horizon AND starting
population, with the state zero automatically contributing zero. -/
theorem expected_and_escape (A:Offspring) (H:IIDFacts A) {ε:ℝ} (hε:0<ε):
    ∃ r:ℝ,1<r ∧ r<2 ∧ ∃ δ M:E,0<δ ∧ δ≠⊤ ∧ M≠⊤ ∧
      (∀ k,0<k→∀ n,δ≤grow (stepKernel A) r n k) ∧
      ∀ n k,reward (stepKernel A) (g A ε) n k≤M:=by
  obtain ⟨r,hr,hr2,q,_,hq,hbad⟩:=growth_lower A H
  obtain ⟨a,ha,hat⟩:=supercritical_atom A
  obtain ⟨δ,hδ,hδt,hgrow⟩:=uniform_growth (stepKernel A) (step_stochastic A)
    hr hr2 hq hat (p_le_one A a) ha hbad (fun k=>step_constant_lower A k a)
  obtain ⟨e,he,henv⟩:=summable_envelope A H hr hε
  let M:E:=(∑' j,e j)*(1/δ)
  have hM:M≠⊤:=ENNReal.mul_ne_top he (by
    rw [one_div]
    exact ENNReal.inv_ne_top.mpr (ne_of_gt hδ))
  have hpoint:∀ k:ℕ,g A ε k≤∑' j,e j*ind (Interval r j) k:=by
    intro k
    by_cases hk:k=0
    · rw [hk,g_zero]; exact zero_le
    · obtain ⟨j,hI⟩:=interval_cover hr (Nat.pos_of_ne_zero hk)
      have hle:e j*ind (Interval r j) k≤∑' i,e i*ind (Interval r i) k:=ENNReal.le_tsum j
      rw [ind_true hI,mul_one] at hle
      exact (henv j k hI).trans hle
  refine ⟨r,hr,hr2,δ,M,hδ,hδt,hM,hgrow,?_⟩
  intro n k
  refine (reward_mono (stepKernel A) hpoint n k).trans ?_
  rw [reward_tsum]
  simp_rw [reward_mul]
  have hocc:=occupation_bound (stepKernel A) (step_stochastic A) hr hδ hδt hgrow
  refine (ENNReal.tsum_le_tsum (fun j=>mul_le_mul' le_rfl (hocc j n k))).trans_eq ?_
  unfold M; rw [ENNReal.tsum_mul_right]

/-- Mark-weighted kernel for multiplying a path weight by 1+t at
each marked step. -/
def expK (P D:Kernel) (t:E):Kernel:=fun k l=>P k l+t*D k l

def expIter (P D:Kernel) (t:E) (n:ℕ):Weight:=iterateK (expK P D t) (const 1) n

lemma app_exp (P D:Kernel) (t:E) (f:Weight) (k:ℕ):
    applyK (expK P D t) f k=applyK P f k+t*applyK D f k:=by
  unfold expK applyK
  simp_rw [add_mul,mul_assoc]
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left]

lemma app_const_mark (D:Kernel) (c:E) (k:ℕ):
    applyK D (const c) k=c*applyK D (const 1) k:=by
  rw [show const c=(fun l=>c*const 1 l) by funext l; simp [const],app_mul]

/-- A discrete nonnegative kernel version of the exponential-moment
argument: a uniform bound M on expected marked counts implies a
uniformly bounded positive exponential moment. We check it by finite
recurrence rather than assuming a stopping-time/Markov inequality. -/
theorem finite_exp_moment (P D:Kernel) (hP:Stochastic P) {M:E} (hM:M≠⊤)
    (hbound:∀ n k,reward P (applyK D (const 1)) n k≤M):
    ∃ t:E,0<t ∧ t≠⊤ ∧ ∀ n k,expIter P D t n k≤2:=by
  let C:E:=2*(M+1)
  have hC:C≠⊤:=ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨hM,by simp⟩)
  have hC0:C≠0:=by
    unfold C
    have hh:(1:E)≤M+1:=by
      calc (1:E)=0+1:=(zero_add _).symm
           _≤M+1:=add_le_add zero_le le_rfl
    exact mul_ne_zero (by simp) (ne_of_gt (lt_of_lt_of_le zero_lt_one hh))
  let t:=C⁻¹
  have ht:0<t:=by
    exact pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr hC)
  have htt:t≠⊤:=ENNReal.inv_ne_top.mpr hC0
  have htM:2*t*M≤1:=by
    calc
      _ = (2*M)*t:=by ac_rfl
      _ ≤ C*t:=mul_le_mul' (mul_le_mul' le_rfl (le_self_add : M≤M+1)) le_rfl
      _ =1:=ENNReal.mul_inv_cancel hC0 hC
  refine ⟨t,ht,htt,?_⟩
  let g:=applyK D (const 1)
  have hi:∀ n k:ℕ,expIter P D t n k≤1+2*t*reward P g n k ∧ expIter P D t n k≤2:=by
    intro n
    induction n with
    | zero =>
      intro k
      simp [expIter,iterateK,reward,const]
    | succ n ih =>
      intro k
      have hstep:expIter P D t (n+1) k≤1+2*t*reward P g (n+1) k:=by
        change applyK (expK P D t) (expIter P D t n) k≤_
        rw [app_exp]
        refine (add_le_add (app_mono_f P (fun l=>(ih l).1) k)
          (mul_le_mul' le_rfl (app_mono_f D (fun l=>(ih l).2) k))).trans_eq ?_
        have hconst:(fun l:ℕ=>1+2*t*reward P g n l)=(fun l=>const 1 l+(2*t)*reward P g n l):=rfl
        rw [hconst,app_add,app_one P hP,app_mul]
        change 1+2*t*applyK P (reward P g n) k+t*applyK D (const 2) k=_
        rw [app_const_mark D 2,reward]
        unfold g
        simp only [mul_add]
        ac_rfl
      have hb:1+2*t*reward P g (n+1) k≤2:=by
        calc
          _≤1+2*t*M:=add_le_add le_rfl (mul_le_mul' le_rfl (hbound (n+1) k))
          _≤1+1:=add_le_add le_rfl htM
          _=2:=by norm_num
      exact ⟨hstep,hstep.trans hb⟩
  exact fun n k=>(hi n k).2

theorem actual_marked_bound (A:Offspring) (H:IIDFacts A) {ε:ℝ} (hε:0<ε):
    ∃ r:ℝ,1<r ∧ r<2 ∧ ∃ δ M t:E,0<δ ∧ δ≠⊤ ∧ M≠⊤ ∧ 0<t ∧ t≠⊤ ∧
      (∀ k,0<k→∀ n,δ≤grow (stepKernel A) r n k) ∧
      (∀ n k,reward (stepKernel A) (g A ε) n k≤M) ∧
      (∀ n k,expIter (stepKernel A) (markKernel A ε) t n k≤2):=by
  obtain ⟨r,hr,hr2,δ,M,hδ,hδt,hM,hgrow,hbound⟩:=expected_and_escape A H hε
  have he:applyK (markKernel A ε) (const 1)=g A ε:=funext (mark_reward A ε)
  obtain ⟨t,ht,htt,hMoment⟩:=finite_exp_moment (stepKernel A) (markKernel A ε)
    (step_stochastic A) hM (by rwa [he])
  exact ⟨r,hr,hr2,δ,M,t,hδ,hδt,hM,ht,htt,hgrow,hbound,hMoment⟩

#print axioms expected_and_escape
#print axioms finite_exp_moment
#print axioms actual_marked_bound
end Branching

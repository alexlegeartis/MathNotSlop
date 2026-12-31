import Growth

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped ENNReal BigOperators
namespace Branching

/-- Exact multiplicative population intervals, including a possibly
empty interval. Zero is excluded by the positive lower endpoint. -/
def Interval (r:ℝ) (j k:ℕ):Prop:=r^j≤(k:ℝ) ∧ (k:ℝ)<r^(j+1)

def Above (r:ℝ) (j k:ℕ):Prop:=r^(j+1)≤(k:ℝ)

lemma interval_pos {r:ℝ} (hr:1<r) {j k:ℕ} (h:Interval r j k):0<k:=by
  exact_mod_cast (lt_of_lt_of_le (pow_pos (lt_trans zero_lt_one hr) j) h.1)

lemma above_not_in {r:ℝ} {j k:ℕ} (h:Above r j k):¬Interval r j k:=by
  intro hk; exact (not_lt_of_ge h) hk.2

lemma good_leaves {r:ℝ} (hr:1<r) {j k l:ℕ}
    (hI:Interval r j k) (hG:Good r k l):Above r j l:=by
  unfold Above
  rw [pow_succ']
  exact (mul_le_mul_of_nonneg_left hI.1 (lt_trans zero_lt_one hr).le).trans hG

lemma good_stays_above {r:ℝ} (hr:1<r) {j k l:ℕ}
    (hk:Above r j k) (hh:Good r k l):Above r j l:=by
  have hkr:0≤(k:ℝ):=Nat.cast_nonneg k
  have h1:(k:ℝ)≤r*(k:ℝ):=by simpa using mul_le_mul_of_nonneg_right hr.le hkr
  exact hk.trans (h1.trans hh)

/-- Probability weight of avoiding an interval at all of the next
N positions, INCLUDING the position at time zero. -/
def avoid (P:Kernel) (I:ℕ→Prop):ℕ→Weight
  | 0=>const 1
  | n+1=>fun k=>ind (fun l=>¬I l) k*applyK P (avoid P I n) k

/-- Disjoint last-visit decomposition of the complementary event:
either the last visit is now, or one occurs strictly later. This
finite recursion avoids an external strong Markov/stopping theorem. -/
def lastHit (P:Kernel) (I:ℕ→Prop):ℕ→Weight
  | 0=>const 0
  | n+1=>fun k=>ind I k*applyK P (avoid P I n) k+applyK P (lastHit P I n) k

lemma avoid_last_partition (P:Kernel) (hP:Stochastic P) (I:ℕ→Prop) (n k:ℕ):
    avoid P I n k+lastHit P I n k=1:=by
  induction n generalizing k with
  | zero => simp [avoid,lastHit,const]
  | succ n ih =>
    simp only [avoid,lastHit]
    rw [←add_assoc,←add_mul]
    have h:ind (fun l=>¬I l) k+ind I k=1:=by rw [add_comm,ind_compl]
    rw [h,one_mul,←app_add]
    have he:(fun l=>avoid P I n l+lastHit P I n l)=const 1:=funext ih
    rw [he,app_one P hP]

lemma lastHit_le_one (P:Kernel) (hP:Stochastic P) (I:ℕ→Prop) (n k:ℕ):
    lastHit P I n k≤1:=by
  calc
    _=0+lastHit P I n k:=(zero_add _).symm
    _≤avoid P I n k+lastHit P I n k:=add_le_add zero_le le_rfl
    _=1:=avoid_last_partition P hP I n k

/-- Starting above I, every growth-only history avoids I. -/
lemma avoid_above (P:Kernel) {r:ℝ} (hr:1<r) (j n k:ℕ) (hk:Above r j k):
    grow P r n k≤avoid P (Interval r j) n k:=by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [grow_succ,avoid]
    rw [ind_true (P:=fun l=>¬Interval r j l) (above_not_in hk),one_mul]
    unfold applyK
    apply ENNReal.tsum_le_tsum
    intro l
    by_cases hl:Good r k l
    · rw [goodK,restrict_true P (Good r) k l hl]
      exact mul_le_mul' le_rfl (ih l (good_stays_above hr hk hl))
    · rw [goodK,restrict_false P (Good r) k l hl,zero_mul]; exact zero_le

/-- Conditional on a visit, the entire future window can avoid that
interval with probability at least the lower bound for growth. -/
lemma no_return (P:Kernel) {r:ℝ} (hr:1<r) (j n k:ℕ) (hk:Interval r j k):
    grow P r (n+1) k≤applyK P (avoid P (Interval r j) n) k:=by
  rw [grow_succ]
  unfold applyK
  apply ENNReal.tsum_le_tsum
  intro l
  by_cases hl:Good r k l
  · rw [goodK,restrict_true P (Good r) k l hl]
    exact mul_le_mul' le_rfl (avoid_above P hr j n l (good_leaves hr hk hl))
  · rw [goodK,restrict_false P (Good r) k l hl,zero_mul]; exact zero_le

/-- Uniform expected occupation: each visit has probability ≥δ of
being the last visit before the horizon. The disjoint last-visit
weights sum to at most one, so δ times expected visits is at most
one. This proves the essential new occupation step directly. -/
theorem occupation_bound (P:Kernel) (hP:Stochastic P) {r:ℝ} (hr:1<r)
    {δ:E} (hδ:0<δ) (hδt:δ≠⊤) (hgrow:∀ k,0<k→∀ n,δ≤grow P r n k):
    ∀ j n k:ℕ,reward P (ind (Interval r j)) n k≤1/δ:=by
  intro j n k
  let I:=Interval r j
  have hterm:∀ n k:ℕ,δ*ind I k ≤ ind I k*applyK P (avoid P I n) k:=by
    intro n k
    by_cases hi:I k
    · rw [ind_true hi,mul_one,one_mul]
      exact (hgrow k (interval_pos hr hi) (n+1)).trans (no_return P hr j n k hi)
    · rw [ind_false hi,mul_zero,zero_mul]
  have hbound:∀ n k:ℕ,δ*reward P (ind I) n k≤lastHit P I n k:=by
    intro n
    induction n with
    | zero => intro k; simp [reward,lastHit,const]
    | succ n ih =>
      intro k
      simp only [reward,lastHit,mul_add]
      apply add_le_add (hterm n k)
      rw [←app_mul]
      exact app_mono_f P ih k
  have he:δ*reward P (ind I) n k≤1:=(hbound n k).trans (lastHit_le_one P hP I n k)
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt hδ)) (Or.inl hδt)).mpr (mul_comm δ _ ▸ he)

/-- Every positive integer is covered by one multiplicative interval.
This is the exact coverage needed for the occupation-weighted envelope. -/
lemma interval_cover {r:ℝ} (hr:1<r) {k:ℕ} (hk:0<k):∃ j:ℕ,Interval r j k:=by
  have hExist:∃ j:ℕ,(k:ℝ)<r^j:=pow_unbounded_of_one_lt (k:ℝ) hr
  let j:=Nat.find hExist
  have hj:(k:ℝ)<r^j:=Nat.find_spec hExist
  have hj0:j≠0:=by
    intro h
    have h1:(1:ℝ)≤(k:ℝ):=by exact_mod_cast hk
    exact (not_lt_of_ge h1) (by simpa [h] using hj)
  refine ⟨j-1,?_,?_⟩
  · exact le_of_not_gt (Nat.find_min hExist (by omega : j-1<j))
  · have he:j-1+1=j:=by omega
    rwa [he]

#print axioms occupation_bound
end Branching

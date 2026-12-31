import Rows

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped ENNReal BigOperators Topology
open Filter
namespace Branching

def Good (r:ℝ) (k l:ℕ):Prop := r*(k:ℝ)≤(l:ℝ)
def goodK (P:Kernel) (r:ℝ):Kernel:=restrictK P (Good r)
def badK (P:Kernel) (r:ℝ):Kernel:=restrictK P (fun k l=>¬Good r k l)
def badProb (P:Kernel) (r:ℝ):Weight:=applyK (badK P r) (const 1)
def grow (P:Kernel) (r:ℝ) (n:ℕ):Weight:=iterateK (goodK P r) (const 1) n

/-- The finite-horizon weight of first growth failure. Its recursion
is disjoint first failure, not an assumed infinite path event. -/
def fail (P:Kernel) (r:ℝ):ℕ→Weight
  | 0=>const 0
  | n+1=>fun k=>badProb P r k+applyK (goodK P r) (fail P r n) k

lemma grow_zero (P:Kernel) (r:ℝ) (k:ℕ):grow P r 0 k=1:=rfl
lemma grow_succ (P:Kernel) (r:ℝ) (n k:ℕ):
    grow P r (n+1) k=applyK (goodK P r) (grow P r n) k:=rfl

lemma grow_fail_partition (P:Kernel) (hP:Stochastic P) (r:ℝ) (n k:ℕ):
    grow P r n k+fail P r n k=1:=by
  induction n generalizing k with
  | zero => simp [grow_zero,fail,const]
  | succ n ih =>
    rw [grow_succ,fail]
    calc
      _ = applyK (goodK P r) (grow P r n) k+
          applyK (goodK P r) (fail P r n) k+badProb P r k:=by
        change applyK (goodK P r) (grow P r n) k+(badProb P r k+applyK (goodK P r) (fail P r n) k)=_
        ac_rfl
      _ = applyK (goodK P r) (fun l=>grow P r n l+fail P r n l) k+badProb P r k:=by rw [app_add]
      _ = applyK (goodK P r) (const 1) k+badProb P r k:=by
        rw [show (fun l=>grow P r n l+fail P r n l)=const 1 from funext ih]
      _ = 1:=by
        unfold goodK badProb badK
        rw [splitK,app_one P hP]

lemma good_progress {r:ℝ} (hr:1<r) {k l:ℕ} (hk:0<k) (h:Good r k l):k<l:=by
  have hkr:0<(k:ℝ):=Nat.cast_pos.mpr hk
  have hlt:(k:ℝ)<r*(k:ℝ):=by simpa using mul_lt_mul_of_pos_right hr hkr
  exact_mod_cast hlt.trans_le h

lemma good_atom {r:ℝ} (hr:r<2) {a k:ℕ} (ha:2≤a):Good r k (k*a):=by
  unfold Good
  rw [Nat.cast_mul]
  have ha':r≤(a:ℝ):=hr.le.trans (by exact_mod_cast ha)
  simpa [mul_comm] using mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg k)

/-- A restricted transition expectation is bounded by any upper bound
valid throughout its restricted support. -/
lemma restrict_bound (P:Kernel) (hP:Stochastic P) (A:ℕ→ℕ→Prop)
    (f:Weight) (b:E) (k:ℕ) (h:∀ l,A k l→f l≤b):
    applyK (restrictK P A) f k≤b:=by
  rw [←app_const P hP b k]
  unfold applyK
  apply ENNReal.tsum_le_tsum
  intro l
  by_cases hl:A k l
  · rw [restrict_true P A k l hl]
    exact mul_le_mul' le_rfl (h l hl)
  · rw [restrict_false P A k l hl,zero_mul]
    exact zero_le

def tailBudget (q:E) (k:ℕ):E:=∑' j:ℕ,q^(k+j)

lemma tailBudget_step (q:E) (k:ℕ):tailBudget q k=q^k+tailBudget q (k+1):=by
  unfold tailBudget
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [add_zero]
  congr 1
  apply tsum_congr
  intro j
  congr 1
  omega

lemma tailBudget_formula (q:E) (k:ℕ):
    tailBudget q k=q^k*(∑' j:ℕ,q^j):=by
  unfold tailBudget
  simp_rw [pow_add]
  rw [ENNReal.tsum_mul_left]

lemma tailBudget_mono {q:E} (hq:q≤1) {k l:ℕ} (hkl:k≤l):
    tailBudget q l≤tailBudget q k:=by
  rw [tailBudget_formula,tailBudget_formula]
  exact mul_le_mul' (pow_le_pow_right_of_le_one' hq hkl) le_rfl

/-- Explicit geometric first-failure bound using the even simpler
fact that good integer populations increase by at least one. -/
lemma fail_bound (P:Kernel) (hP:Stochastic P) {r:ℝ} (hr:1<r)
    {q:E} (hq:q<1) (hbad:∀ k,0<k→badProb P r k≤q^k)
    (n k:ℕ) (hk:0<k):fail P r n k≤tailBudget q k:=by
  induction n generalizing k with
  | zero => exact zero_le
  | succ n ih =>
    rw [fail]
    have he:applyK (goodK P r) (fail P r n) k≤tailBudget q (k+1):=by
      apply restrict_bound P hP (Good r)
      intro l hl
      have hkl:=good_progress hr hk hl
      exact (ih l (lt_trans hk hkl)).trans (tailBudget_mono hq.le (Nat.succ_le_of_lt hkl))
    calc
      _ ≤ q^k+tailBudget q (k+1):=add_le_add (hbad k hk) he
      _ =tailBudget q k:=(tailBudget_step q k).symm

lemma tailBudget_small {q:E} (hq:q<1):
    ∃ K:ℕ,0<K ∧ ∀ k≥K,tailBudget q k≤(1/2:E):=by
  let S:E:=∑' j:ℕ,q^j
  have hS:S≠⊤:=(tsum_geometric_lt_top.mpr hq).ne
  have hS1:1≤S:=by
    have h: q^0≤S:=ENNReal.le_tsum 0
    simpa using h
  have hp:0<(1/2:E)/S:=ENNReal.div_pos (by norm_num) hS
  have ht:∀ᶠ k:ℕ in atTop,q^k<(1/2:E)/S:=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq).eventually (gt_mem_nhds hp)
  obtain ⟨K,hK⟩:=eventually_atTop.mp ht
  refine ⟨K+1,Nat.succ_pos K,fun k hk=>?_⟩
  rw [tailBudget_formula]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one hS1)))
    (Or.inl hS)).mp (hK k (le_trans (Nat.le_succ K) hk)).le

lemma large_growth (P:Kernel) (hP:Stochastic P) {r:ℝ} (hr:1<r)
    {q:E} (hq:q<1) (hbad:∀ k,0<k→badProb P r k≤q^k):
    ∃ K:ℕ,0<K ∧ ∀ k≥K,∀ n, (1/2:E)≤grow P r n k:=by
  obtain ⟨K,hK,ht⟩:=tailBudget_small hq
  refine ⟨K,hK,fun k hk n=>?_⟩
  have hf:fail P r n k≤(1/2:E):=(fail_bound P hP hr hq hbad n k (lt_of_lt_of_le hK hk)).trans (ht k hk)
  have h1:grow P r n k+fail P r n k=1:=grow_fail_partition P hP r n k
  have h2:(1/2:E)+(1/2:E)≤grow P r n k+(1/2:E):=by
    calc
      _=1:=ENNReal.add_halves 1
      _=grow P r n k+fail P r n k:=h1.symm
      _≤_:=add_le_add le_rfl hf
  exact ENNReal.le_of_add_le_add_right (by simp) h2

/-- Uniform positive escape probability for every positive initial
population and every finite horizon. The small states use the
explicit all-a-offspring row, not a new probabilistic premise. -/
theorem uniform_growth (P:Kernel) (hP:Stochastic P) {r:ℝ} (hr:1<r) (hr2:r<2)
    {q t:E} (hq:q<1) (ht:0<t) (ht1:t≤1) {a:ℕ} (ha:2≤a)
    (hbad:∀ k,0<k→badProb P r k≤q^k)
    (hatom:∀ k,t^k≤P k (k*a)):
    ∃ δ:E,0<δ ∧ δ≠⊤ ∧ ∀ k,0<k→∀ n,δ≤grow P r n k:=by
  obtain ⟨K,hK,hlarge⟩:=large_growth P hP hr hq hbad
  let α:=t^K
  have ha0:0<α:=ENNReal.pow_pos ht K
  have ha1:α≤1:=by simpa [α] using pow_le_pow_right_of_le_one' ht1 (Nat.zero_le K)
  let bound:ℕ→E:=fun k=>α^(K-k)*(1/2:E)
  have hbound:∀ n k:ℕ,0<k→bound k≤grow P r n k:=by
    intro n
    induction n with
    | zero =>
      intro k hk
      rw [grow_zero]
      exact (mul_le_mul' (by simpa using pow_le_pow_right_of_le_one' ha1 (Nat.zero_le (K-k)))
        (by norm_num:(1/2:E)≤1)).trans_eq (one_mul 1)
    | succ n ih =>
      intro k hk
      by_cases hkK:K≤k
      · have he:bound k=(1/2:E):=by simp [bound,Nat.sub_eq_zero_of_le hkK]
        exact he ▸ hlarge k hkK (n+1)
      · let l:=k*a
        have hgood:Good r k l:=good_atom hr2 ha
        have hl0:0<l:=Nat.mul_pos hk (by omega)
        have hkl:k<l:=good_progress hr hk hgood
        have hG:α≤goodK P r k l:=by
          rw [goodK,restrict_true (P:=P) (A:=Good r) k l hgood]
          exact (pow_le_pow_right_of_le_one' ht1 (le_of_lt (lt_of_not_ge hkK))).trans (hatom k)
        have hexp:K-l≤K-k-1:=by omega
        have hpow:α^(K-k-1)≤α^(K-l):=pow_le_pow_right_of_le_one' ha1 hexp
        have hb:α^(K-k-1)*(1/2:E)≤grow P r n l:=
          (mul_le_mul' hpow le_rfl).trans (ih l hl0)
        have hstep:bound k≤goodK P r k l*grow P r n l:=by
          calc
            bound k=α*(α^(K-k-1)*(1/2:E)):=by
              unfold bound
              have he:K-k=(K-k-1)+1:=by omega
              calc
                α^(K-k)*(1/2:E)=α^((K-k-1)+1)*(1/2:E):=by congr 2
                _=α*(α^(K-k-1)*(1/2:E)):=by rw [pow_succ',mul_assoc]
            _≤_:=mul_le_mul' hG hb
        rw [grow_succ,applyK]
        exact hstep.trans (ENNReal.le_tsum l)
  let δ:=α^K*(1/2:E)
  have hδ:0<δ:=ENNReal.mul_pos_iff.mpr ⟨ENNReal.pow_pos ha0 K,by norm_num⟩
  have hδle:δ≤(1/2:E):=by
    unfold δ
    simpa using mul_le_mul' (show α^K≤1 by simpa using pow_le_pow_right_of_le_one' ha1 (Nat.zero_le K)) (le_refl (1/2:E))
  refine ⟨δ,hδ,ne_top_of_le_ne_top (by simp) hδle,?_⟩
  intro k hk n
  have he:δ≤bound k:=by
    unfold δ bound
    exact mul_le_mul' (pow_le_pow_right_of_le_one' ha1 (Nat.sub_le K k)) le_rfl
  exact he.trans (hbound n k hk)

#print axioms fail_bound
#print axioms uniform_growth
end Branching

import ProcessEval
import Mathlib.MeasureTheory.Group.Arithmetic

set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace Branching
universe u
variable {Ω:Type u} 

/-- Literal forward Galton-Watson recursion starting from a
deterministic integer z at row n. -/
def state (X:ℕ→ℕ→Ω→ℕ) (n z:ℕ):ℕ→Ω→ℕ
  | 0,_=>z
  | T+1,ω=>pop (readRow X (n+T) (state X n z T ω) ω)

lemma state_shift (X:ℕ→ℕ→Ω→ℕ) (T n z:ℕ) (ω:Ω):
    state X n z (T+1) ω=state X (n+1) (pop (readRow X n z ω)) T ω:=by
  induction T generalizing n z with
  | zero => simp [state]
  | succ T ih =>
    change pop (readRow X (n+(T+1)) (state X n z (T+1) ω) ω)=
      pop (readRow X (n+1+T) (state X (n+1) (pop (readRow X n z ω)) T ω) ω)
    rw [ih n z]
    have he:n+(T+1)=n+1+T:=by omega
    rw [he]

lemma state_zero (X:ℕ→ℕ→Ω→ℕ) (T n:ℕ) (ω:Ω):
    state X n 0 T ω=0:=by
  induction T with
  | zero=>rfl
  | succ T ih =>
    change pop (readRow X (n+T) (state X n 0 T ω) ω)=0
    rw [ih]
    simp [pop]

/-- Count the exact maximal within-generation event over the actual
reproduction row of the random positive population. -/
def markedAt (A:Offspring) (ε:ℝ) (X:ℕ→ℕ→Ω→ℕ) (n z T:ℕ) (ω:Ω):Prop:=
  BadRow A ε (state X n z T ω) (readRow X (n+T) (state X n z T ω) ω)

def markNat (A:Offspring) (ε:ℝ) (X:ℕ→ℕ→Ω→ℕ) (n z T:ℕ) (ω:Ω):ℕ:=by
  classical exact if markedAt A ε X n z T ω then 1 else 0

def countMarks (A:Offspring) (ε:ℝ) (X:ℕ→ℕ→Ω→ℕ) (n z T:ℕ) (ω:Ω):ℕ:=
  ∑ i∈Finset.range T,markNat A ε X n z i ω

lemma mark_shift (A:Offspring) (ε:ℝ) (X:ℕ→ℕ→Ω→ℕ) (i n z:ℕ) (ω:Ω):
    markNat A ε X n z (i+1) ω=
    markNat A ε X (n+1) (pop (readRow X n z ω)) i ω:=by
  classical
  unfold markNat markedAt
  rw [state_shift]
  have he:n+(i+1)=n+1+i:=by omega
  rw [he]

lemma count_shift (A:Offspring) (ε:ℝ) (X:ℕ→ℕ→Ω→ℕ) (T n z:ℕ) (ω:Ω):
    countMarks A ε X n z (T+1) ω=markNat A ε X n z 0 ω+
      countMarks A ε X (n+1) (pop (readRow X n z ω)) T ω:=by
  unfold countMarks
  rw [Finset.sum_range_succ']
  simp_rw [mark_shift A ε X]
  ac_rfl

lemma count_mono (A:Offspring) (ε:ℝ) (X:ℕ→ℕ→Ω→ℕ) (n z:ℕ) (ω:Ω):
    Monotone (fun T=>countMarks A ε X n z T ω):=by
  apply monotone_nat_of_le_succ
  intro T
  rw [countMarks,countMarks,Finset.sum_range_succ]
  exact Nat.le_add_right _ _

lemma mark_factor (A:Offspring) (ε:ℝ) (t:E) (X:ℕ→ℕ→Ω→ℕ) (n z:ℕ) (ω:Ω):
    expFactor A ε t z (readRow X n z ω)=(1+t)^markNat A ε X n z 0 ω:=by
  classical
  unfold expFactor markNat markedAt
  simp only [state,Nat.add_zero]
  by_cases h:BadRow A ε z (readRow X n z ω) <;> simp [h,ind]

/-- Exact identification of the nonnegative marked path weight with
the exponential of the actual integer count of the row events. -/
theorem path_eq_count (A:Offspring) (ε:ℝ) (t:E) (X:ℕ→ℕ→Ω→ℕ) (T n z:ℕ) (ω:Ω):
    pathProduct X (expFactor A ε t) T n z ω=(1+t)^countMarks A ε X n z T ω:=by
  induction T generalizing n z with
  | zero => simp [pathProduct,countMarks]
  | succ T ih =>
    rw [pathProduct,count_shift,pow_add,mark_factor,ih]

/-- Every growth-only finite path from a positive state has positive
population at its endpoint. -/
lemma growth_path_positive (X:ℕ→ℕ→Ω→ℕ) {r:ℝ} (hr:1<r) (T n z:ℕ) (hz:0<z) (ω:Ω):
    pathProduct X (growthFactor r) T n z ω ≤ ind (fun ω=>0<state X n z T ω) ω:=by
  induction T generalizing n z with
  | zero => simp [pathProduct,ind,state,hz]
  | succ T ih =>
    rw [pathProduct]
    unfold growthFactor
    by_cases h:Good r z (pop (readRow X n z ω))
    · rw [ind_true h,one_mul]
      have hpos:0<pop (readRow X n z ω):=lt_trans hz (good_progress hr hz h)
      have he:=ih (n+1) (pop (readRow X n z ω)) hpos
      have hs:(fun ω':Ω=>0<state X n z (T+1) ω') ω=(0<state X (n+1) (pop (readRow X n z ω)) T ω):=
        propext (by
          change (0<state X n z (T+1) ω) ↔ (0<state X (n+1) (pop (readRow X n z ω)) T ω)
          rw [state_shift])
      exact he.trans_eq (ind_equiv (Iff.of_eq hs.symm))
    · rw [ind_false h,zero_mul]
      exact zero_le

section Measurability
variable [MeasurableSpace Ω]

/-- Measurable selection by an integer-valued past state, using its
countable partition of the sample space. -/
lemma measurable_select {β:Type*} [MeasurableSpace β] (z:Ω→ℕ) (F:ℕ→Ω→β)
    (hz:Measurable z) (hF:∀ k,Measurable (F k)):
    Measurable (fun ω=>F (z ω) ω):=by
  intro s hs
  have he:(fun ω=>F (z ω) ω)⁻¹' s=⋃ k:ℕ,({ω|z ω=k}∩(F k)⁻¹' s):=by
    ext ω
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨z ω,rfl,h⟩
    · rintro ⟨k,hk,h⟩
      simpa [hk] using h
  rw [he]
  exact MeasurableSet.iUnion (fun k=>(hz (measurableSet_singleton k)).inter (hF k hs))

lemma readRow_measurable (X:ℕ→ℕ→Ω→ℕ) (hX:∀ n i,Measurable (X n i)) (n k:ℕ):
    Measurable (readRow X n k):=
  measurable_pi_lambda _ (fun i=>hX n i)

lemma state_measurable (X:ℕ→ℕ→Ω→ℕ) (hX:∀ n i,Measurable (X n i)) (T n z:ℕ):
    Measurable (state X n z T):=by
  induction T with
  | zero => exact measurable_const
  | succ T ih =>
    change Measurable (fun ω=>pop (readRow X (n+T) (state X n z T ω) ω))
    apply measurable_select _ (fun k ω=>pop (readRow X (n+T) k ω)) ih
    intro k
    exact (measurable_of_countable (fun x:Row k=>pop x)).comp (readRow_measurable X hX (n+T) k)

lemma markNat_measurable (A:Offspring) (ε:ℝ) (X:ℕ→ℕ→Ω→ℕ)
    (hX:∀ n i,Measurable (X n i)) (n z i:ℕ):
    Measurable (markNat A ε X n z i):=by
  classical
  unfold markNat markedAt
  apply measurable_select _ (fun k ω=>if BadRow A ε k (readRow X (n+i) k ω) then (1:ℕ) else 0)
    (state_measurable X hX i n z)
  intro k
  exact (measurable_of_countable (fun x:Row k=>if BadRow A ε k x then (1:ℕ) else 0)).comp
    (readRow_measurable X hX (n+i) k)

lemma markedAt_measurable (A:Offspring) (ε:ℝ) (X:ℕ→ℕ→Ω→ℕ)
    (hX:∀ n i,Measurable (X n i)) (n z i:ℕ):MeasurableSet {ω|markedAt A ε X n z i ω}:=by
  classical
  have he:{ω|markedAt A ε X n z i ω}= (markNat A ε X n z i)⁻¹' {1}:=by
    ext ω
    by_cases h:markedAt A ε X n z i ω <;> simp [markNat,h]
  rw [he]
  exact (markNat_measurable A ε X hX n z i) (measurableSet_singleton 1)

lemma count_measurable (A:Offspring) (ε:ℝ) (X:ℕ→ℕ→Ω→ℕ)
    (hX:∀ n i,Measurable (X n i)) (n z T:ℕ):
    Measurable (countMarks A ε X n z T):=by
  exact Finset.measurable_fun_sum _ (fun i _=>markNat_measurable A ε X hX n z i)

end Measurability

#print axioms state_shift
#print axioms path_eq_count
#print axioms growth_path_positive
#print axioms count_measurable
end Branching

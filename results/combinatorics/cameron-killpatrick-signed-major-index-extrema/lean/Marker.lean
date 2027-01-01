import FinalAlgorithm
namespace SignedExtrema
open scoped BigOperators
open Polynomial
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Optional companion in proof.md: weights may mark the sign as well as the height. -/
def histProd {R : Type*} [CommSemiring R] {m n : ℕ}
    (w : Choice m → R) (h : History m n) : R := ∏ i, w (h i)

@[simp] theorem histProd_cons {R : Type*} [CommSemiring R] {m n : ℕ}
    (w : Choice m→R) (a : Choice m) (h : History m n) :
    histProd w (Fin.cons a h)=w a*histProd w h := by simp [histProd,Fin.prod_univ_succ]

def weightedTable {R : Type*} [CommSemiring R] (S : Finset Pattern)
    (m : ℕ) (w : Choice m→R) : (n : ℕ) → State S m → R
  | 0, t => if t=emptyState S m then 1 else 0
  | n+1,t => ∑ s : State S m, ∑ a : Choice m,
      if admissible s a ∧ nextState s a=t then w a * weightedTable S m w n s else 0

def weightedExact {R : Type*} [CommSemiring R] (S : Finset Pattern)
    (m n : ℕ) (w : Choice m→R) (t : State S m) : R :=
  ∑ h : History m n,
    if good S (List.ofFn h) ∧ stateOf S (List.ofFn h)=t then histProd w h else 0

theorem weightedTable_eq {R : Type*} [CommSemiring R] (S : Finset Pattern)
    (m n : ℕ) (w : Choice m→R) (t : State S m) :
    weightedTable S m w n t = weightedExact S m n w t := by
  induction n generalizing t with
  | zero =>
    rw [weightedTable,weightedExact]
    simp [good,histProd,eq_comm]
  | succ n ih =>
    rw [weightedTable,weightedExact,sum_cons]
    simp_rw [ih,weightedExact]
    calc
      _ = ∑ s : State S m, ∑ a : Choice m, ∑ h : History m n,
          if (admissible s a ∧ nextState s a = t) ∧
            (good S (List.ofFn h) ∧ stateOf S (List.ofFn h) = s)
          then w a * histProd w h else 0 := by
        apply Finset.sum_congr rfl
        intro s hs
        apply Finset.sum_congr rfl
        intro a ha
        by_cases H : admissible s a ∧ nextState s a = t
        · simp only [H,if_true,true_and,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h hh
          split_ifs <;> simp
        · simp [H]
      _ = ∑ a : Choice m, ∑ h : History m n, ∑ s : State S m,
          if (admissible s a ∧ nextState s a = t) ∧
            (good S (List.ofFn h) ∧ stateOf S (List.ofFn h) = s)
          then w a * histProd w h else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro h hh
        rw [Finset.sum_eq_single (stateOf S (List.ofFn h))]
        · simp [good_cons_iff,and_assoc,and_left_comm,and_comm]
        · intro s hs hn
          simp [Ne.symm hn]
        · simp

def weightedA {R : Type*} [CommSemiring R] (S : Finset Pattern) (m n : ℕ) (w : Choice m→R) : R :=
  ∑ s, weightedTable S m w n s

theorem weightedA_exact {R : Type*} [CommSemiring R] (S : Finset Pattern) (m n : ℕ) (w : Choice m→R) :
    weightedA S m n w = ∑ h : History m n, if good S (List.ofFn h) then histProd w h else 0 := by
  unfold weightedA
  simp_rw [weightedTable_eq,weightedExact]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Finset.sum_eq_single (stateOf S (List.ofFn h))]
  · simp
  · intro s hs hn
    simp [Ne.symm hn]
  · simp

def histBars {m n : ℕ} (h : History m n) : ℕ := ∑ i, if (h i).1 then 1 else 0

def wordBars {n : ℕ} (w : Word n) : ℕ := ∑ i, if w.2 i then 1 else 0

theorem bars_unfold {m n : ℕ} (d : Decorated m n) :
    histBars (unfoldWord d)=wordBars d.1 := by
  unfold histBars wordBars
  exact Equiv.sum_comp d.1.1.symm (fun i => if d.1.2 i then 1 else 0)

theorem bars_equiv (S : Finset Pattern) (m n : ℕ)
    (h : {h : History m n // good S (List.ofFn h)}) :
    histBars h.val = wordBars ((admissibleHistEquiv S m n h).val.1) := by
  change histBars h.val = wordBars (foldWord h.val).1
  rw [← unfold_fold h.val,bars_unfold,fold_unfold _ (fold_sorted _)]

def markedA {R : Type*} [CommSemiring R] (S : Finset Pattern) (m n : ℕ) (q z : R) : R :=
  weightedA S m n (fun a => q^a.2.val*z^(if a.1 then 1 else 0))

theorem markedA_exact {R : Type*} [CommSemiring R] (S : Finset Pattern)
    (m n : ℕ) (q z : R) :
    markedA S m n q z =
      ∑ h : History m n, if good S (List.ofFn h) then q^historyWeight h*z^histBars h else 0 := by
  rw [markedA,weightedA_exact]
  apply Finset.sum_congr rfl
  intro h hh
  unfold histProd historyWeight histBars
  by_cases H : good S (List.ofFn h)
  · simp only [H,if_true,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  · simp [H]

theorem markedA_gap {R : Type*} [CommSemiring R] (S : Finset Pattern)
    (m n : ℕ) (q z : R) :
    markedA S m n q z = ∑ w : Word n, ∑ e : GapVec m n,
      if wordAvoids S w ∧ dcount w + gapSum e=m then q^(major w+gapWeight e)*z^wordBars w else 0 := by
  rw [markedA_exact,sum_if_eq_subtype]
  calc
    _ = ∑ p : {p : Word n × GapVec m n // wordAvoids S p.1 ∧ dcount p.1+gapSum p.2=m},
        q^(major p.val.1+gapWeight p.val.2)*z^wordBars p.val.1 := by
      apply Fintype.sum_equiv (admissibleHistEquiv S m n)
      intro h
      rw [admissibleHist_weight S m n h,bars_equiv S m n h]
    _ = ∑ p : Word n × GapVec m n,
      if wordAvoids S p.1 ∧ dcount p.1+gapSum p.2=m then
        q^(major p.1+gapWeight p.2)*z^wordBars p.1 else 0 :=
      (sum_if_eq_subtype (fun p : Word n × GapVec m n => wordAvoids S p.1 ∧ dcount p.1+gapSum p.2=m)
          (fun p => q^(major p.1+gapWeight p.2)*z^wordBars p.1)).symm
    _ = _ := Fintype.sum_prod_type _

theorem markedA_cutoff {R : Type*} [CommSemiring R] (S : Finset Pattern)
    {m M : ℕ} (hm : m≤M) (n : ℕ) (q z : R) :
    markedA S m n q z = ∑ w : Word n, ∑ e : GapVec M n,
      if wordAvoids S w ∧ dcount w+gapSum e=m then q^(major w+gapWeight e)*z^wordBars w else 0 := by
  rw [markedA_gap]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases ha : wordAvoids S w
  · simp only [ha,true_and]
    calc
      _ = ∑ e : {e : GapVec m n // dcount w+gapSum e=m},
          q^(major w+gapWeight e.val)*z^wordBars w :=
        sum_if_eq_subtype (fun e : GapVec m n => dcount w+gapSum e=m) (fun e => q^(major w+gapWeight e)*z^wordBars w)
      _ = ∑ e : {e : GapVec M n // dcount w+gapSum e=m},
          q^(major w+gapWeight e.val)*z^wordBars w := by
        apply Fintype.sum_equiv (cutoffEquiv hm w)
        intro e
        rfl
      _ = _ := (sum_if_eq_subtype (fun e : GapVec M n => dcount w+gapSum e=m)
          (fun e => q^(major w+gapWeight e)*z^wordBars w)).symm
  · simp [ha]

def markedJ {R : Type*} [CommSemiring R] (S : Finset Pattern) (n : ℕ) (q z : R) : R[X] :=
  ∑ w : Word n, if wordAvoids S w then C (q^major w*z^wordBars w)*X^dcount w else 0

theorem markedJ_expand {R : Type*} [CommSemiring R] (S : Finset Pattern)
    (L n : ℕ) (q z : R) :
    markedJ S n q z * geometric L n q =
      ∑ w : Word n, ∑ e : GapVec L n,
        if wordAvoids S w then C (q^(major w+gapWeight e)*z^wordBars w)*X^(dcount w+gapSum e) else 0 := by
  rw [markedJ,geometric_expand,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases h : wordAvoids S w
  · simp only [h,if_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [mul_mul_mul_comm,← map_mul,← pow_add]
    congr 2
    rw [pow_add]
    ac_rfl
  · simp [h]

theorem markedJ_geometric {R : Type*} [CommSemiring R] (S : Finset Pattern)
    {m L : ℕ} (hm : m≤L) (n : ℕ) (q z : R) :
    (markedJ S n q z * geometric L n q).coeff m = markedA S m n q z := by
  rw [markedJ_expand,markedA_cutoff S hm n q z]
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : wordAvoids S w
  · simp only [h,if_true,true_and,coeff_C_mul_X_pow]
    by_cases heq : dcount w+gapSum e=m
    · rw [if_pos heq,if_pos heq.symm]
    · rw [if_neg heq,if_neg (Ne.symm heq)]
  · simp [h]

def boundedMarked {R : Type*} [CommSemiring R] (S : Finset Pattern) (n : ℕ) (q z : R) : R[X] :=
  ∑ m ∈ Finset.range (n+1), C (markedA S m n q z)*X^m

theorem marked_coeff_recovery {R : Type*} [CommRing R] (S : Finset Pattern) (n : ℕ)
    (q z : R) {m : ℕ} (hm : m≤n) :
    (denominator n q * boundedMarked S n q z).coeff m = (markedJ S n q z).coeff m := by
  have h : agree n (boundedMarked S n q z) (markedJ S n q z * geometric n n q) := by
    intro k hk
    rw [markedJ_geometric S hk n q z]
    simp [boundedMarked,Polynomial.finsetSum_coeff,Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]
  calc
    _ = (denominator n q * (markedJ S n q z * geometric n n q)).coeff m :=
      agree_mul n (agree_refl n _) h m hm
    _ = (markedJ S n q z * (denominator n q * geometric n n q)).coeff m := by ac_rfl
    _ = (markedJ S n q z * 1).coeff m :=
      agree_mul n (agree_refl n _) (geometric_cancel n n q) m hm
    _ = _ := by simp

theorem markedJ_support {R : Type*} [CommSemiring R] (S : Finset Pattern) (n : ℕ) (q z : R)
    {k : ℕ} (hk : n<k) : (markedJ S n q z).coeff k=0 := by
  unfold markedJ
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro w hw
  by_cases h : wordAvoids S w
  · have hne : k ≠ dcount w := by have hd := dcount_le w; omega
    rw [if_pos h,coeff_C_mul_X_pow,if_neg hne]
  · simp [h]

def markedMajor {R : Type*} [CommSemiring R] (S : Finset Pattern) (n : ℕ) (q z : R) : R :=
  ∑ w : Word n, if wordAvoids S w then q^major w*z^wordBars w else 0

theorem markedMajor_eval {R : Type*} [CommSemiring R] (S : Finset Pattern)
    (n : ℕ) (q z : R) :
    Polynomial.eval 1 (markedJ S n q z) = markedMajor S n q z := by
  unfold markedJ markedMajor
  simp only [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases h : wordAvoids S w <;> simp [h]

/-- Even bars (the D_n subset), with the same B-type major statistic. -/
theorem parity_projection {R : Type*} [CommRing R] (S : Finset Pattern) (n : ℕ) (q : R) :
    markedMajor S n q 1 + markedMajor S n q (-1) =
      2 * ∑ w : Word n, if wordAvoids S w ∧ Even (wordBars w) then q^major w else 0 := by
  unfold markedMajor
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases h : wordAvoids S w
  · by_cases he : Even (wordBars w)
    · simp [h,he,Even.neg_one_pow he]
      ring
    · have ho : Odd (wordBars w) := Nat.not_even_iff_odd.mp he
      simp [h,he,Odd.neg_one_pow ho]
  · simp [h]

#print axioms weightedTable_eq
#print axioms marked_coeff_recovery
#print axioms markedJ_support
#print axioms markedMajor_eval
#print axioms parity_projection
end
end SignedExtrema

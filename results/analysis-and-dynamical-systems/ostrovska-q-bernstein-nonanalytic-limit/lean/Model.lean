import Basis
open Filter Set Finset
open scoped Topology BigOperators
noncomputable section
namespace QB

-- Source's literal q-integers and factorial, not scaled substitutes.
def qint (q : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, q^i
def sourceFact (q : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, qint q (i+1)
def sourceChoose (q : ℝ) (n k : ℕ) : ℝ := sourceFact q n/(sourceFact q k*sourceFact q (n-k))
def sourceBern (q : ℝ) (n : ℕ) (f : ℝ→ℝ) (x : ℝ) : ℝ :=
    ∑ k ∈ range (n+1), f (qint q k/qint q n)*sourceChoose q n k*x^k*∏ s∈range (n-k),(1-q^s*x)

theorem qint_scaled (q : ℝ) (n : ℕ) : qint q n*(q-1)=q^n-1 := by
  induction n with
  | zero => simp [qint]
  | succ n ih => unfold qint at *; rw [sum_range_succ,pow_succ]; nlinarith

theorem qint_eq {q : ℝ} (hq : 1<q) (n : ℕ) : qint q n=(q^n-1)/(q-1) :=
  (eq_div_iff (ne_of_gt (sub_pos.mpr hq))).2 (qint_scaled q n)

theorem sourceFact_eq {q : ℝ} (hq : 1<q) (n : ℕ) : sourceFact q n=qfact q n/(q-1)^n := by
  unfold sourceFact qfact
  simp_rw [qint_eq hq,prod_div_distrib,prod_const,card_range]

theorem sourceChoose_eq {q : ℝ} (hq : 1<q) {n k : ℕ} (hk : k≤n) : sourceChoose q n k=qchoose q n k := by
  unfold sourceChoose qchoose
  rw [if_pos hk]
  simp_rw [sourceFact_eq hq]
  have he : (q-1)^k*(q-1)^(n-k)=(q-1)^n := by rw [←pow_add,Nat.add_sub_of_le hk]
  field_simp [fun i => (fact_pos hq i).ne',pow_ne_zero _ (sub_pos.mpr hq).ne']
  rw [he]

theorem sourceNode_eq {q : ℝ} (hq : 1<q) {n k : ℕ} (hn : 0<n) : qint q k/qint q n=node q n k := by
  rw [qint_eq hq,qint_eq hq,node]
  field_simp [(sub_pos.mpr hq).ne',(hp q hq n hn).ne']

theorem sourceBern_eq {q : ℝ} (hq : 1<q) {n : ℕ} (hn : 0<n) (f : ℝ→ℝ) (x : ℝ) :
    sourceBern q n f x=bern q n f x := by
  unfold sourceBern bern basis
  apply sum_congr rfl
  intro k hk
  rw [sourceNode_eq hq hn,sourceChoose_eq hq (by have := mem_range.mp hk; omega)]
  ring

end QB

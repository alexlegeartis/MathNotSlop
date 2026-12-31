import Final
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset Set Polynomial Classical
open scoped BigOperators
namespace CMP

/-- The polynomial used by the oracle is exactly the k-entry coefficient
table constructed by the rational expressions. No symbolic expansion of
exponential size is required. -/
theorem piece_from_coeff_table {m k:ℕ} (x:QV (m+k)) (a:QV m) (l:Fin (m+k-1))
    (hk:0<k) :
    piece x a l=∑ r:Fin k,Polynomial.monomial (r:ℕ) (exprPieceCoeff x a l r).eval := by
  ext j
  rw [Polynomial.finsetSum_coeff]
  by_cases hj:j<k
  · let r:Fin k:=⟨j,hj⟩
    rw [Finset.sum_eq_single r]
    · rw [Polynomial.coeff_monomial,if_pos rfl,exprPieceCoeff_eval]
    · intro i hi hir
      have hneq:(i:ℕ)≠j:=fun h=>hir (Fin.ext h)
      simp [Polynomial.coeff_monomial,hneq]
    · intro hn; exact (hn (Finset.mem_univ _)).elim
  · have hd:(piece x a l).natDegree<j:= (natDegree_piece x a l).trans_lt (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd]
    symm; apply Finset.sum_eq_zero
    intro r hr
    have hne:(r:ℕ)≠j:=by intro he; have hh:=r.isLt; omega
    simp [Polynomial.coeff_monomial,hne]

/-- Counted list scan, structurally identical to findSome?. It performs at
most one root test per element and may stop earlier. -/
def countedScan {A B:Type*} (f:A→Option B) : List A→Option B×ℕ
  | []=>(none,0)
  | a::l=>match f a with
    | some b=>(some b,1)
    | none=>let z:=countedScan f l; (z.1,z.2+1)

lemma countedScan_fst {A B:Type*} (f:A→Option B) (l:List A) :
    (countedScan f l).1=l.findSome? f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [countedScan,List.findSome?_cons]; split <;> simp_all

lemma countedScan_snd {A B:Type*} (f:A→Option B) (l:List A) :
    (countedScan f l).2 ≤ l.length := by
  induction l with
  | nil=>simp [countedScan]
  | cons a l ih=>
    simp [countedScan]
    split <;> simp_all

theorem exact_scan_count {m k:ℕ} (S:SignTest) (x:QV (m+k)) (a:QV m) :
    let f:=fun l:Fin (m+k-1)=>(testPiece S x a l).map (fun t=>(l,t))
    let L:=List.finRange (m+k-1)
    (countedScan f L).1=scanPieces S x a ∧ (countedScan f L).2 ≤ m+k-1 := by
  dsimp only
  exact ⟨countedScan_fst _ _,(countedScan_snd _ _).trans (by simp)⟩

/-- Generic polynomial-time rational primitives used by the arithmetic
charge model. The standard binary algorithms for integer addition,
multiplication, comparison, division and gcd reduction imply these typed
contracts. The evaluation/size composition lemmas are proved in Expr,
not included as hypotheses here. -/
structure RationalPrimitives where
  opBound : Budget
  addSteps : ℚ→ℚ→ℕ
  subSteps : ℚ→ℚ→ℕ
  mulSteps : ℚ→ℚ→ℕ
  divSteps : ℚ→ℚ→ℕ
  cmpSteps : ℚ→ℚ→ℕ
  unarySteps : ℚ→ℕ
  primitive_bound : ∀ q r B,Fits q B→Fits r B→
      addSteps q r ≤ opBound.eval B ∧ subSteps q r ≤ opBound.eval B ∧
      mulSteps q r ≤ opBound.eval B ∧ divSteps q r ≤ opBound.eval B ∧
      cmpSteps q r ≤ opBound.eval B ∧ unarySteps q ≤ opBound.eval B

/-- Concrete primitive step count for straight-line expression evaluation,
where each binary node is executed exactly once. -/
def exprSteps (A:RationalPrimitives) : RExpr→ℕ
  | .atom _=>0
  | .add a b=>exprSteps A a+exprSteps A b+A.addSteps a.eval b.eval
  | .sub a b=>exprSteps A a+exprSteps A b+A.subSteps a.eval b.eval
  | .mul a b=>exprSteps A a+exprSteps A b+A.mulSteps a.eval b.eval
  | .div a b=>exprSteps A a+exprSteps A b+A.divSteps a.eval b.eval
  | .max a b=>exprSteps A a+exprSteps A b+A.cmpSteps a.eval b.eval
  | .neg a | .abs a=>exprSteps A a+A.unarySteps a.eval

theorem expr_charge_valid (A:RationalPrimitives) (e:RExpr) (B:ℕ) (h:e.Leaves B) :
    exprSteps A e ≤ e.cost A.opBound B := by
  induction e with
  | atom q=>exact Nat.zero_le _
  | add x y ix iy=>
    let H:=(x.size+y.size+1)*(B+1)
    have hx:= (x.eval_fits B h.1).mono (Nat.mul_le_mul_right (B+1) (show x.size ≤ x.size+y.size+1 by omega))
    have hy:= (y.eval_fits B h.2).mono (Nat.mul_le_mul_right (B+1) (show y.size ≤ x.size+y.size+1 by omega))
    exact Nat.add_le_add (Nat.add_le_add (ix h.1) (iy h.2)) (A.primitive_bound _ _ H hx hy).1
  | sub x y ix iy=>
    let H:=(x.size+y.size+1)*(B+1)
    have hx:= (x.eval_fits B h.1).mono (Nat.mul_le_mul_right (B+1) (show x.size ≤ x.size+y.size+1 by omega))
    have hy:= (y.eval_fits B h.2).mono (Nat.mul_le_mul_right (B+1) (show y.size ≤ x.size+y.size+1 by omega))
    exact Nat.add_le_add (Nat.add_le_add (ix h.1) (iy h.2)) (A.primitive_bound _ _ H hx hy).2.1
  | mul x y ix iy=>
    let H:=(x.size+y.size+1)*(B+1)
    have hx:= (x.eval_fits B h.1).mono (Nat.mul_le_mul_right (B+1) (show x.size ≤ x.size+y.size+1 by omega))
    have hy:= (y.eval_fits B h.2).mono (Nat.mul_le_mul_right (B+1) (show y.size ≤ x.size+y.size+1 by omega))
    exact Nat.add_le_add (Nat.add_le_add (ix h.1) (iy h.2)) (A.primitive_bound _ _ H hx hy).2.2.1
  | div x y ix iy=>
    let H:=(x.size+y.size+1)*(B+1)
    have hx:= (x.eval_fits B h.1).mono (Nat.mul_le_mul_right (B+1) (show x.size ≤ x.size+y.size+1 by omega))
    have hy:= (y.eval_fits B h.2).mono (Nat.mul_le_mul_right (B+1) (show y.size ≤ x.size+y.size+1 by omega))
    exact Nat.add_le_add (Nat.add_le_add (ix h.1) (iy h.2)) (A.primitive_bound _ _ H hx hy).2.2.2.1
  | max x y ix iy=>
    let H:=(x.size+y.size+1)*(B+1)
    have hx:= (x.eval_fits B h.1).mono (Nat.mul_le_mul_right (B+1) (show x.size ≤ x.size+y.size+1 by omega))
    have hy:= (y.eval_fits B h.2).mono (Nat.mul_le_mul_right (B+1) (show y.size ≤ x.size+y.size+1 by omega))
    exact Nat.add_le_add (Nat.add_le_add (ix h.1) (iy h.2)) (A.primitive_bound _ _ H hx hy).2.2.2.2.1
  | neg x ix | abs x ix =>
    let H:=(x.size+1)*(B+1)
    have hx:= (x.eval_fits B h).mono (Nat.mul_le_mul_right (B+1) (show x.size ≤ x.size+1 by omega))
    exact Nat.add_le_add (ix h) (A.primitive_bound _ 0 H hx (fits_zero.mono (Nat.zero_le _))).2.2.2.2.2

/-- Polynomial bit-time arithmetic charge for the complete rational forest,
including each coefficient and certificate. Each literal bound has been
proved for the actual root sample, not assumed by the separation theorem. -/
theorem query_primitive_charge {S:SignTest} (R:KnownRootComplexity S) (A:RationalPrimitives)
    {m k B C s:ℕ} {x:QV (m+k)} {a:QV m} (hx:∀ j,Fits (x j) B) (ha:∀ i,Fits (a i) C)
    (hn:m+k ≤ s) (hB:B ≤ s) (hC:C ≤ s) {t:ℚ} (ht:Fits t ((sampleBound R).eval s)) :
    ((queryExpressions x a t).map (exprSteps A)).sum ≤ queryArithmeticCost R A.opBound x a t s := by
  unfold queryArithmeticCost
  let L:=queryExpressions x a t
  change (L.map (exprSteps A)).sum ≤ (L.map (RExpr.cost A.opBound ((commonLeafBound R).eval s))).sum
  have h:∀ e∈L,exprSteps A e ≤ e.cost A.opBound ((commonLeafBound R).eval s):=
    fun e he=>expr_charge_valid A e _ (queryExpr_leaves R hx ha hn hB hC ht e he)
  clear_value L
  induction L with
  | nil=>simp
  | cons e L ih=>
    have he:=h e (by simp)
    have hL:=ih (fun z hz=>h z (by simp [hz]))
    simp
    omega

#print axioms piece_from_coeff_table
#print axioms exact_scan_count
#print axioms expr_charge_valid
end CMP

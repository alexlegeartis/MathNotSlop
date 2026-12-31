import Expr
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset Polynomial Classical
open scoped BigOperators
namespace CMP

def exprTV {m k:ℕ} (x:QV (m+k)) (a:QV m) (j:Fin (m+k)) : RExpr :=
  exprDot (fun i=>exprD x i j) (fun i=>.atom (a i))
def exprL1 {m k:ℕ} (x:QV (m+k)) (a:QV m) : RExpr :=
  exprSum (fun j=>.abs (exprTV x a j))
def exprSign {m k:ℕ} (x:QV (m+k)) (a:QV m) (i:Fin m) : RExpr :=
  exprDot (exprD x i) (fun j=>.atom (signVec x a j))
def exprSpline {m k:ℕ} (x:QV (m+k)) (t:ℚ) (i:Fin m) : RExpr :=
  .neg (exprDot (exprD x i)
    (fun j=>rpow (.max (.sub (.atom (x j)) (.atom t)) (.atom 0)) (k-1)))
def exprObjective {m k:ℕ} (x:QV (m+k)) (y:QV (m+k)) (i:Fin m) : RExpr :=
  .neg (exprDot (exprD x i) (fun j=>.atom (y j)))

lemma exprTV_eval {m k:ℕ} (x:QV (m+k)) (a:QV m) (j:Fin (m+k)) :
    (exprTV x a j).eval=qtv (D x) a j := by simp [exprTV,exprDot_eval,exprD_eval,RExpr.eval,qtv]
lemma exprL1_eval {m k:ℕ} (x:QV (m+k)) (a:QV m) :
    (exprL1 x a).eval=ql1 (qtv (D x) a) := by simp [exprL1,exprSum_eval,RExpr.eval,exprTV_eval,ql1]
lemma exprSign_eval {m k:ℕ} (x:QV (m+k)) (a:QV m) (i:Fin m) :
    (exprSign x a i).eval=qmv (D x) (signVec x a) i := by simp [exprSign,exprDot_eval,exprD_eval,RExpr.eval,qmv,qdot]
lemma exprSpline_eval {m k:ℕ} (x:QV (m+k)) (t:ℚ) (i:Fin m) :
    (exprSpline x t i).eval= -qspline x t i := by simp [exprSpline,exprDot_eval,exprD_eval,RExpr.eval,qspline,qmv,qdot]
lemma exprObjective_eval {m k:ℕ} (x:QV (m+k)) (y:QV (m+k)) (i:Fin m) :
    (exprObjective x y i).eval= -qmv (D x) y i := by simp [exprObjective,exprDot_eval,exprD_eval,RExpr.eval,qmv,qdot]

def tvOps (m n:ℕ):ℕ := m*(dOps n+3)+1
def l1Ops (m n:ℕ):ℕ := n*(tvOps m n+2)+1
def signOps (n:ℕ):ℕ := n*(dOps n+3)+1
def splineOps (n k:ℕ):ℕ := n*(dOps n+6*k+3)+2

lemma exprTV_size {m k:ℕ} (x:QV (m+k)) (a:QV m) (j:Fin (m+k)) :
    (exprTV x a j).size  ≤  tvOps m (m+k) :=
  exprDot_size _ _ (fun i=>exprD_size x i j) (fun _=>le_rfl)
lemma exprL1_size {m k:ℕ} (x:QV (m+k)) (a:QV m) :
    (exprL1 x a).size  ≤  l1Ops m (m+k) := by
  unfold exprL1 l1Ops
  apply exprSum_size
  intro j
  simp [RExpr.size]
  exact exprTV_size x a j
lemma exprSign_size {m k:ℕ} (x:QV (m+k)) (a:QV m) (i:Fin m) :
    (exprSign x a i).size  ≤  signOps (m+k) :=
  exprDot_size _ _ (exprD_size x i) (fun _=>le_rfl)
lemma exprObjective_size {m k:ℕ} (x:QV (m+k)) (y:QV (m+k)) (i:Fin m) :
    (exprObjective x y i).size  ≤  signOps (m+k)+1 := by
  unfold exprObjective
  simp only [RExpr.size]
  exact Nat.add_le_add_right (exprDot_size _ _ (exprD_size x i) (fun _=>show 1 ≤ 1 from le_rfl)) 1
lemma exprSpline_size {m k:ℕ} (x:QV (m+k)) (t:ℚ) (i:Fin m) :
    (exprSpline x t i).size  ≤  splineOps (m+k) k := by
  unfold exprSpline splineOps
  simp only [RExpr.size]
  have h:=exprDot_size (exprD x i) (fun j=>rpow
    (.max (.sub (.atom (x j)) (.atom t)) (.atom 0)) (k-1))
    (A:=dOps (m+k)) (B:=6*k+1) (exprD_size x i) (fun j=>by
      have h:=rpow_size (.max (.sub (.atom (x j)) (.atom t)) (.atom 0)) (k-1)
      simp [RExpr.size] at h
      omega)
  have he:dOps (m+k)+(6*k+1)+2=dOps (m+k)+6*k+3:=by omega
  rw [he] at h
  omega

lemma exprTV_leaves {m k B:ℕ} {x:QV (m+k)} {a:QV m}
    (hx:∀ j,Fits (x j) B) (ha:∀ i,Fits (a i) B) (j:Fin (m+k)) :
    (exprTV x a j).Leaves B := exprDot_leaves _ _ (fun i=>exprD_leaves hx i j) ha
lemma exprL1_leaves {m k B:ℕ} {x:QV (m+k)} {a:QV m}
    (hx:∀ j,Fits (x j) B) (ha:∀ i,Fits (a i) B) :
    (exprL1 x a).Leaves B := exprSum_leaves _ (fun j=>exprTV_leaves hx ha j)
lemma exprSign_leaves {m k B:ℕ} {x:QV (m+k)} (hx:∀ j,Fits (x j) B) (a:QV m) (i:Fin m) :
    (exprSign x a i).Leaves B := exprDot_leaves _ _ (exprD_leaves hx i) (fun j=>(fits_qsgn _).mono (Nat.zero_le _))
lemma exprSpline_leaves {m k B:ℕ} {x:QV (m+k)} (hx:∀ j,Fits (x j) B) {t:ℚ} (ht:Fits t B) (i:Fin m) :
    (exprSpline x t i).Leaves B :=
  exprDot_leaves _ _ (exprD_leaves hx i) (fun j=>rpow_leaves
    (show (.max (.sub (.atom (x j)) (.atom t)) (.atom 0):RExpr).Leaves B from
      ⟨⟨hx j,ht⟩,fits_zero.mono (Nat.zero_le _)⟩) _)

local notation "Xb" => Budget.X
def dOpsBound : Budget := 4*Xb+5
def uOpsBound : Budget := Xb*(Xb*(dOpsBound+2)+2)+3
def tvOpsBound : Budget := Xb*(dOpsBound+3)+1
def l1OpsBound : Budget := Xb*(tvOpsBound+2)+1
def pieceOpsBound : Budget := Xb*(Xb*(dOpsBound+5*Xb+10)+2)+1
def signOpsBound : Budget := Xb*(dOpsBound+3)+1
def splineOpsBound : Budget := Xb*(dOpsBound+6*Xb+3)+2
def commonOps : Budget := dOpsBound+uOpsBound+tvOpsBound+l1OpsBound+pieceOpsBound+signOpsBound+splineOpsBound+5

lemma exprSize_DOM {m k s:ℕ} (hn:m+k ≤ s) (x:QV (m+k)) (a:QV m) (y:QV (m+k)) (t:ℚ) :
    (exprL1 x a).size ≤ commonOps.eval s ∧
    (∀ j,(exprTV x a j).size ≤ commonOps.eval s) ∧
    (∀ i,(exprSign x a i).size ≤ commonOps.eval s) ∧
    (∀ i,(exprSpline x t i).size ≤ commonOps.eval s) ∧
    (∀ l r,(exprPieceCoeff x a l r).size ≤ commonOps.eval s) ∧
    (∀ i,(exprObjective x y i).size ≤ commonOps.eval s) ∧
    (exprU x).size ≤ commonOps.eval s := by
  have hm:m ≤ s:=by omega
  have hk:k ≤ s:=by omega
  have hd:dOps (m+k) ≤ dOpsBound.eval s:=by simp [dOps,dOpsBound]; omega
  have ht:tvOps m (m+k) ≤ tvOpsBound.eval s:=by simp [tvOps,tvOpsBound]; gcongr
  have hl:l1Ops m (m+k) ≤ l1OpsBound.eval s:=by
    simp [l1Ops,l1OpsBound]
    exact Nat.mul_le_mul hn (Nat.add_le_add_right ht 2)
  have hsg:signOps (m+k) ≤ signOpsBound.eval s:=by simp [signOps,signOpsBound]; gcongr
  have hsp:splineOps (m+k) k ≤ splineOpsBound.eval s:=by simp [splineOps,splineOpsBound]; gcongr
  have hp:pieceOps m k ≤ pieceOpsBound.eval s:=by simp [pieceOps,pieceOpsBound]; gcongr
  have hu:uOps m (m+k) ≤ uOpsBound.eval s:=by simp [uOps,uOpsBound]; gcongr
  simp only [commonOps,ev_add,ev_5]
  exact ⟨(exprL1_size x a).trans (hl.trans (by omega)),
    fun j=>(exprTV_size x a j).trans (ht.trans (by omega)),
    fun i=>(exprSign_size x a i).trans (hsg.trans (by omega)),
    fun i=>(exprSpline_size x t i).trans (hsp.trans (by omega)),
    fun l r=>(exprPieceCoeff_size x a l r).trans (hp.trans (by omega)),
    fun i=>(exprObjective_size x y i).trans ((Nat.add_le_add_right hsg 1).trans (by omega)),
    (exprU_size x).trans (hu.trans (by omega))⟩

def commonLeafBound {S:SignTest} (R:KnownRootComplexity S) : Budget:=Xb+sampleBound R+1
def eachExprCostBound {S:SignTest} (R:KnownRootComplexity S) (op:Budget) : Budget :=
  commonOps * .comp op (commonOps*(commonLeafBound R+1))

lemma uniform_expr_cost {S:SignTest} (R:KnownRootComplexity S) (op:Budget)
    {e:RExpr} {s:ℕ} (hs:e.size ≤ commonOps.eval s) :
    e.cost op ((commonLeafBound R).eval s) ≤ (eachExprCostBound R op).eval s := by
  apply (RExpr.cost_bound op _ e).trans
  simp [eachExprCostBound]
  apply Nat.mul_le_mul hs
  exact op.monotone (Nat.mul_le_mul_right _ hs)

/-- All expressions used in a query, charging every sign-test coefficient
and both possible kinds of certificate. This is an upper budget even when
the actual scan stops early. A rational t=0 can be charged if no failing
piece is found. -/
def queryExpressions {m k:ℕ} (x:QV (m+k)) (a:QV m) (t:ℚ) : List RExpr :=
  [exprL1 x a] ++ List.ofFn (exprTV x a) ++ List.ofFn (exprSign x a) ++
  List.ofFn (exprSpline x t) ++
  (List.finRange (m+k-1)).flatMap (fun l=>List.ofFn (fun r:Fin k=>exprPieceCoeff x a l r))

lemma queryExpr_count {m k:ℕ} (x:QV (m+k)) (a:QV m) (t:ℚ) :
    (queryExpressions x a t).length=1+(m+k)+m+m+(m+k-1)*k := by
  simp [queryExpressions,List.length_flatMap,List.map_const,List.sum_replicate,Nat.mul_comm] <;> omega

lemma queryExpr_count_bound {m k s:ℕ} (hn:m+k ≤ s) (x:QV (m+k)) (a:QV m) (t:ℚ) :
    (queryExpressions x a t).length ≤ 1+3*s+s*s := by
  rw [queryExpr_count]
  have h:(m+k-1)*k ≤ s*s:=Nat.mul_le_mul (by omega) (by omega)
  omega

lemma queryExpr_size {m k s:ℕ} (hn:m+k ≤ s) (x:QV (m+k)) (a:QV m) (t:ℚ)
    (e:RExpr) (he:e∈queryExpressions x a t) : e.size ≤ commonOps.eval s := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=exprSize_DOM hn x a x t
  simp only [queryExpressions,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ofFn,List.mem_flatMap] at he
  rcases he with (((((rfl|⟨j,rfl⟩)|⟨i,rfl⟩)|⟨i,rfl⟩)|⟨l,hl,r,hr⟩))
  · exact h1
  · exact h2 _
  · exact h3 _
  · exact h4 _
  · rw [←hr]; exact h5 _ _

def queryArithmeticCost {S:SignTest} (R:KnownRootComplexity S) (op:Budget)
    {m k:ℕ} (x:QV (m+k)) (a:QV m) (t:ℚ) (s:ℕ) : ℕ :=
  ((queryExpressions x a t).map (RExpr.cost op ((commonLeafBound R).eval s))).sum

lemma list_sum_map_bound {A:Type*} (l:List A) (f:A→ℕ) (B:ℕ)
    (h:∀ e∈l,f e ≤ B) : (l.map f).sum ≤ l.length*B := by
  induction l with
  | nil=>simp
  | cons a l ih=>
    have h1:=h a (by simp)
    have h2:=ih (fun e he=>h e (by simp [he]))
    simp [Nat.succ_mul]
    omega

theorem queryArithmeticCost_bound {S:SignTest} (R:KnownRootComplexity S) (op:Budget)
    {m k s:ℕ} (hn:m+k ≤ s) (x:QV (m+k)) (a:QV m) (t:ℚ) :
    queryArithmeticCost R op x a t s ≤ (1+3*s+s*s)*(eachExprCostBound R op).eval s := by
  unfold queryArithmeticCost
  exact (list_sum_map_bound _ _ _ (fun e he=>uniform_expr_cost R op (queryExpr_size hn x a t e he))).trans
    (Nat.mul_le_mul_right _ (queryExpr_count_bound hn x a t))

/-- All literal inputs in the query-expression forest are bounded: original
data, query vector, sign values, rational root samples, and the binomial
coefficients which are obtained from Pascal's triangle. -/
lemma queryExpr_leaves {S:SignTest} (R:KnownRootComplexity S)
    {m k B C s:ℕ} {x:QV (m+k)} {a:QV m} (hx:∀ j,Fits (x j) B) (ha:∀ i,Fits (a i) C)
    (hn:m+k ≤ s) (hB:B ≤ s) (hC:C ≤ s) {t:ℚ} (ht:Fits t ((sampleBound R).eval s))
    (e:RExpr) (he:e∈queryExpressions x a t) : e.Leaves ((commonLeafBound R).eval s) := by
  have hs:s ≤ (commonLeafBound R).eval s:=by simp [commonLeafBound]; omega
  have hsample:(sampleBound R).eval s ≤ (commonLeafBound R).eval s:=by simp [commonLeafBound]; omega
  have hx':∀ j,Fits (x j) ((commonLeafBound R).eval s):=fun j=>(hx j).mono (hB.trans hs)
  have ha':∀ i,Fits (a i) ((commonLeafBound R).eval s):=fun i=>(ha i).mono (hC.trans hs)
  simp only [queryExpressions,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ofFn,List.mem_flatMap] at he
  rcases he with (((((rfl|⟨j,rfl⟩)|⟨i,rfl⟩)|⟨i,rfl⟩)|⟨l,hl,r,hr⟩))
  · exact exprL1_leaves hx' ha'
  · exact exprTV_leaves hx' ha' _
  · exact exprSign_leaves hx' a _
  · exact exprSpline_leaves hx' (ht.mono hsample) _
  · rw [←hr]
    exact exprPieceCoeff_leaves hx ha (hB.trans hs) (hC.trans hs) (show k ≤ (commonLeafBound R).eval s from (by omega : k ≤ s).trans hs) _ _

#print axioms queryArithmeticCost_bound
#print axioms queryExpr_leaves
end CMP

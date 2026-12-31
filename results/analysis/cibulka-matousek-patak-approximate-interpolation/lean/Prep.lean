import Solve
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset Polynomial Classical
open scoped BigOperators Matrix
namespace CMP

local notation "Xb" => Budget.X

def exprRho {m k:ℕ} (x:QV (m+k)) : RExpr :=
  .div (.atom 1) (.mul (.atom 4) (exprU x))
def exprCenter {m k:ℕ} (x:QV (m+k)) : RExpr :=
  .mul (.atom 2) (exprRho x)
def exprRadius {m k:ℕ} (x:QV (m+k)) : RExpr :=
  .mul (.atom (m:ℚ)) (.add (.atom 1) (.atom (invMax x)))

lemma exprRho_eval {m k:ℕ} (x:QV (m+k)) : (exprRho x).eval=rhoq x := by simp [exprRho,RExpr.eval,exprU_eval,rhoq]
lemma exprCenter_eval {m k:ℕ} (x:QV (m+k)) (i:Fin m) :
    (exprCenter x).eval=centerq x i := by simp [exprCenter,RExpr.eval,exprRho_eval,centerq]
lemma exprRadius_eval {m k:ℕ} (x:QV (m+k)) : (exprRadius x).eval=Rq x := by rfl

def prepExpressions {m k:ℕ} (x y:QV (m+k)) : List RExpr :=
  (List.finRange m).flatMap (fun i=>List.ofFn (exprD x i)) ++
    [exprU x,exprRho x,exprCenter x,exprRadius x] ++ List.ofFn (exprObjective x y)

def prepOps : Budget := commonOps+10
def prepLeaf (I:KnownInverse) : Budget := Xb+invDataBound I+2
def prepEachCost (I:KnownInverse) (op:Budget) : Budget :=
  prepOps * .comp op (prepOps*(prepLeaf I+1))

lemma prepExprCount {m k s:ℕ} (hn:m+k ≤ s) (x y:QV (m+k)) :
    (prepExpressions x y).length ≤ s*s+s+4 := by
  simp [prepExpressions,List.length_flatMap,List.map_const,List.sum_replicate]
  have h:m*(m+k) ≤ s*s:=Nat.mul_le_mul (by omega) hn
  omega

lemma prepExprSize {m k s:ℕ} (hn:m+k ≤ s) (x y:QV (m+k)) (e:RExpr) (he:e∈prepExpressions x y) :
    e.size ≤ prepOps.eval s := by
  have hD:dOps (m+k) ≤ dOpsBound.eval s:=by simp [dOps,dOpsBound]; omega
  obtain ⟨_,_,_,_,_,hobj,hu⟩:=exprSize_DOM hn x (fun _=>0) y 0
  have hD':dOpsBound.eval s ≤ commonOps.eval s:=by simp [commonOps]; omega
  simp only [prepExpressions,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ofFn,List.mem_flatMap] at he
  rcases he with ((⟨i,hi,j,rfl⟩|rfl|rfl|rfl|rfl)|⟨i,rfl⟩)
  · exact (exprD_size x _ _).trans (hD.trans (hD'.trans (by simp [prepOps])))
  · exact hu.trans (by simp [prepOps])
  · simp [exprRho,RExpr.size,prepOps]; omega
  · simp [exprCenter,exprRho,RExpr.size,prepOps]; omega
  · simp [exprRadius,RExpr.size,prepOps] <;> omega
  · exact (hobj _).trans (by simp [prepOps])

lemma prepCostEach {I:KnownInverse} (op:Budget) {s:ℕ} {e:RExpr} (h:e.size ≤ prepOps.eval s) :
    e.cost op ((prepLeaf I).eval s) ≤ (prepEachCost I op).eval s := by
  apply (RExpr.cost_bound op _ e).trans
  simp [prepEachCost]
  exact Nat.mul_le_mul h (op.monotone (Nat.mul_le_mul_right _ h))

def prepLoopCharge (I:KnownInverse) (op:Budget) : Budget :=
    (Xb+1)*(Xb+1)*(Xb+1)*(.comp op (prepOps*(prepLeaf I+1)+1))

def prepTimeBound (I:KnownInverse) (op:Budget) : Budget :=
  (Xb*Xb+Xb+4)*prepEachCost I op+.comp I.bitSteps (Xb+dBound)+prepLoopCharge I op

/-- Work to construct the exact rational body data: matrix entries, rational
Gaussian inverse, radius maxima, objective, center, and their elementary
finite indexing / comparison overhead. -/
def prepTime (I:KnownInverse) (op:Budget) {m k:ℕ} (x y:QV (m+k)) (B:ℕ) : ℕ :=
  let s:=m+k+B
  ((prepExpressions x y).map (RExpr.cost op ((prepLeaf I).eval s))).sum+
    I.inverseSteps m (M x).transpose+(prepLoopCharge I op).eval s

theorem prepTime_bound (I:KnownInverse) (op:Budget) {m k B:ℕ} {x:QV (m+k)}
    (hx:StrictMono x) (hk:0<k) (hxB:∀ j,Fits (x j) B) (y:QV (m+k)) :
    prepTime I op x y B ≤ (prepTimeBound I op).eval (m+k+B) := by
  unfold prepTime
  dsimp only
  let s:=m+k+B
  have hn:m+k ≤ s:=by dsimp [s]; omega
  have hB:B ≤ s:=by dsimp [s]; omega
  have h1:=list_sum_map_bound (prepExpressions x y) (RExpr.cost op ((prepLeaf I).eval s))
    ((prepEachCost I op).eval s) (fun e he=>prepCostEach op (prepExprSize hn x y e he))
  have h2:=h1.trans (Nat.mul_le_mul_right _ (prepExprCount hn x y))
  have hdet:((M x).transpose).det≠0:=by rw [Matrix.det_transpose]; exact M_det_ne_zero hx hk
  have hfit:∀ i j,Fits ((M x).transpose i j) (dBits (m+k) B):=fun i j=>fits_D hxB j (left i)
  have h3:=I.inverse_cost m (M x).transpose (dBits (m+k) B) hdet hfit
  have h4:=h3.trans (I.bitSteps.monotone (Nat.add_le_add (show m ≤ s by omega) (dBits_le hn hB)))
  change _ ≤ (prepTimeBound I op).eval s
  simp only [prepTimeBound,ev_add,ev_mul,ev_X,ev_comp,ev_4]
  dsimp [s] at h2 h4 ⊢
  omega

lemma prepExprLeaves (I:KnownInverse) {m k B:ℕ} {x y:QV (m+k)} (hx:StrictMono x)
    (hk:0<k) (hxB:∀ j,Fits (x j) B) (hyB:∀ j,Fits (y j) B)
    (e:RExpr) (he:e∈prepExpressions x y) : e.Leaves ((prepLeaf I).eval (m+k+B)) := by
  let s:=m+k+B
  have hn:m+k ≤ s:=by dsimp [s]; omega
  have hB:B ≤ s:=by dsimp [s]; omega
  have hs:s ≤ (prepLeaf I).eval s:=by simp [prepLeaf] <;> omega
  have hinv:(invDataBound I).eval s ≤ (prepLeaf I).eval s:=by simp [prepLeaf] <;> omega
  have hx':∀ j,Fits (x j) ((prepLeaf I).eval s):=fun j=>(hxB j).mono (hB.trans hs)
  have hy':∀ j,Fits (y j) ((prepLeaf I).eval s):=fun j=>(hyB j).mono (hB.trans hs)
  have h1:Fits 1 ((prepLeaf I).eval s):=fits_one.mono (Nat.zero_le _)
  have h2:Fits 2 ((prepLeaf I).eval s):=(fits_nat_bound 2 1 (by norm_num)).mono (by simp [prepLeaf] <;> omega)
  have h4:Fits 4 ((prepLeaf I).eval s):=(fits_nat_bound 4 2 (by norm_num)).mono (by simp [prepLeaf] <;> omega)
  have hu: (exprU x).Leaves ((prepLeaf I).eval s):=exprU_leaves hx'
  simp only [prepExpressions,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ofFn,List.mem_flatMap] at he
  rcases he with ((⟨i,hi,j,rfl⟩|rfl|rfl|rfl|rfl)|⟨i,rfl⟩)
  · exact exprD_leaves hx' _ _
  · exact hu
  · exact ⟨h1,h4,hu⟩
  · exact ⟨h2,h1,h4,hu⟩
  · refine ⟨(fits_nat m).mono ((show m≤s by omega).trans hs),h1,?_⟩
    exact (fits_invMax (invEntries_bound I hx hk hxB hn hB)).mono hinv
  · exact exprDot_leaves _ _ (exprD_leaves hx' _) hy'

theorem complete_polytime_nontrivial {S:SignTest} (R:KnownRootComplexity S) (op:Budget)
    (I:KnownInverse) (G:KnownGLS) :
    ∃ P:Budget,∀ m k (x y:QV (m+k)) (B s:ℕ) (hx:StrictMono x) (hm:0<m) (hk:2 ≤ k)
      (hKS:KnownKS (show 0<k by omega) x),
      (∀ j,Fits (x j) B)→(∀ j,Fits (y j) B)→
      |((optValue R op G hx hm hk hKS B y s:ℚ):ℝ)-delta k x (rvec y)| ≤ (2:ℝ)⁻¹^s ∧
      prepTime I op x y B+optTime R op G hx hk hKS B y s ≤ P.eval (m+k+B+s) := by
  obtain ⟨P,hP⟩:=uniform_optTime R op I G
  refine ⟨prepTimeBound I op+P,?_⟩
  intro m k x y B s hx hm hk hKS hxB hyB
  refine ⟨approx_optValue R op G hx hm hk hKS B y s,?_⟩
  have hp:=prepTime_bound I op hx (show 0<k by omega) hxB y
  have ho:=hP m k x y B s hx hm hk hKS hxB hyB
  simp only [ev_add]
  exact Nat.add_le_add (hp.trans ((prepTimeBound I op).monotone (by omega))) ho

#print axioms complete_polytime_nontrivial
end CMP

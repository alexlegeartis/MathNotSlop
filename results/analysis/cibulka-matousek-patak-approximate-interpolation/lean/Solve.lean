import ArithmeticOracle
import Edge
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Finset Polynomial Metric Classical
open scoped BigOperators Matrix
namespace CMP

/-- Exact, generic known rational matrix inverse computation: polynomial
binary lengths and bit-time, not specific to divided differences. Standard
fraction-free elimination / Hadamard minor bounds. -/
structure KnownInverse where
  outputBits : Budget
  bitSteps : Budget
  inverseSteps : ∀ n:ℕ, Matrix (Fin n) (Fin n) ℚ→ℕ
  fits_inverse : ∀ n (A:Matrix (Fin n) (Fin n) ℚ) H, A.det≠0→
    (∀ i j,Fits (A i j) H)→∀ i j,Fits (A⁻¹ i j) (outputBits.eval (n+H))
  inverse_cost : ∀ n (A:Matrix (Fin n) (Fin n) ℚ) H, A.det≠0→
    (∀ i j,Fits (A i j) H)→inverseSteps n A  ≤  bitSteps.eval (n+H)

/-- A generic separating-hyperplane response for a rational query to any
real convex body, independent of interpolation. -/
inductive StrongAnswer {d:ℕ} (C:Set (V d)) (a:QV d) where
  | inside : rvec a∈C→StrongAnswer C a
  | outside : (u:QV d)→(b:ℚ)→(∀ z∈C,dot (rvec u) z  ≤  (b:ℝ))→
      ((b:ℝ)<dot (rvec u) (rvec a))→StrongAnswer C a

def StrongAnswer.fit {d:ℕ} {C:Set (V d)} {a:QV d} (ans:StrongAnswer C a) (B:ℕ) : Prop :=
  match ans with
  | .inside _=>True
  | .outside u b _ _=>(∀ i,Fits (u i) B)∧Fits b B

def toStrong {m k:ℕ} {x:QV (m+k)} {a:QV m} (ans:SepAnswer x a) : StrongAnswer (K x) a :=
  match ans with
  | .inside h=>.inside h
  | .outside cert=>.outside cert.normal cert.beta cert.valid cert.strict

lemma toStrong_fit {m k:ℕ} {x:QV (m+k)} {a:QV m} (ans:SepAnswer x a) (B:ℕ) :
    (toStrong ans).fit B ↔ AnswerBits ans B := by cases ans <;> rfl

/-- Oracle interface carries a transparent input-encoded bit upper charge.
The bound is proved for the actual rational separation implementation. -/
structure StrongOracle {d:ℕ} (C:Set (V d)) where
  run : ∀ a:QV d,StrongAnswer C a
  charge : QV d→ℕ→ℕ

def WellBounded {d:ℕ} (C:Set (V d)) (c:QV d) (r R:ℚ) : Prop :=
  0<r ∧ 0<R ∧ IsCompact C ∧ Convex ℝ C ∧
  (∀ z:V d,(∑ i,(z i-(c i:ℝ))^2)  ≤  (r:ℝ)^2→z∈C) ∧
  (∀ z∈C,(∑ i,z i^2)  ≤  (R:ℝ)^2)

def encoding {d:ℕ} (c v:QV d) (r R:ℚ) (L:ℕ) : Prop :=
  (∀ i,Fits (c i) L)∧(∀ i,Fits (v i) L)∧Fits r L∧Fits R L

lemma euclidean_inner {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) {hk:0<k} (hKS:KnownKS hk x)
    {z:V m} (h:∑ i,(z i-(centerq x i:ℝ))^2  ≤  (rhoq x:ℝ)^2) : z∈K x := by
  have hr:0  ≤  (rhoq x:ℝ):=by exact_mod_cast (rhoq_pos x).le
  apply inner_ball hx hKS
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  have h1:(z i-(centerq x i:ℝ))^2  ≤  ∑ j,(z j-(centerq x j:ℝ))^2:=
    Finset.single_le_sum (f:=fun j:Fin m=>(z j-(centerq x j:ℝ))^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  have h2:|z i-(centerq x i:ℝ)|  ≤  (rhoq x:ℝ):=by
    have he:=h1.trans h
    rw [←sq_abs (z i-(centerq x i:ℝ))] at he
    by_contra! hn
    nlinarith [abs_nonneg (z i-(centerq x i:ℝ))]
  simpa [Real.norm_eq_abs,rvec] using h2

theorem wellBounded_K {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hm:0<m) {hk:0<k}
    (hKS:KnownKS hk x) : WellBounded (K x) (centerq x) (rhoq x) (Rq x) :=
  ⟨rhoq_pos x,Rq_pos hm,isCompact_K hx (hk:=hk),convex_K x,
    fun z hz=>euclidean_inner hx hKS hz,fun z hz=>outer_ball hx (hk:=hk) hm hz⟩

def objQ {m k:ℕ} (x y:QV (m+k)) : QV m :=
    fun i=>-qmv (D x) y i
lemma objQ_real {m k:ℕ} (x y:QV (m+k)) (a:V m) :
    dot (rvec (objQ x y)) a=objective x (rvec y) a := by
  have he:rvec (objQ x y)= -mv (rmat (D x)) (rvec y):=by
    funext i; unfold objQ rvec; push_cast
    exact congrArg Neg.neg (congrFun (qmv_cast (D x) y) i)
  rw [he,dot_comm,dot_neg_right,dot_comm,objective]

/-- Generic dyadic-accuracy optimization theorem of Grötschel–Lovász–
Schrijver (1981). The supplied oracle is arbitrary and must actually have
the polybounded output and time specified; the theorem does not mention
splines, divided differences, or interpolation. Cost bounds are uniform
over all bodies with the same oracle budget polynomials. -/
structure KnownGLS where
  optimize : ∀ (d:ℕ) (C:Set (V d)), QV d→ℚ→ℚ→QV d → StrongOracle C→ℕ→ℚ
  bitSteps : ∀ (d:ℕ) (C:Set (V d)), QV d→ℚ→ℚ→QV d → StrongOracle C→ℕ→ℕ
  correct : ∀ d (C:Set (V d)) c r R v (O:StrongOracle C) s,
    0<d→WellBounded C c r R→∀ z∈C,(∀ w∈C,dot (rvec v) w  ≤  dot (rvec v) z)→
    |((optimize d C c r R v O s:ℚ):ℝ)-dot (rvec v) z|  ≤   (2:ℝ)⁻¹^s
  output_size : ∀ d (C:Set (V d)) c r R v (O:StrongOracle C) s,
    Fits (optimize d C c r R v O s) (bitSteps d C c r R v O s+1)
  complexity : ∀ (out time:Budget),∃ cost:Budget,∀ d (C:Set (V d)) c r R v (O:StrongOracle C) L s,
    0<d→WellBounded C c r R→encoding c v r R L→
    (∀ a:QV d,∀ H:ℕ,(∀ i,Fits (a i) H)→
      (O.run a).fit (out.eval (d+L+H)) ∧ O.charge a H  ≤  time.eval (d+L+H))→
    bitSteps d C c r R v O s  ≤  cost.eval (d+L+s)


local notation "Xb" => Budget.X

/-- The upper charge includes all rational expression trees, all root
tests, and polynomially many elementary comparisons, indexing operations
and Pascal-table additions. A primitive rational operation on operands
of a common magnitude-bit bound is charged op.eval of that bound. -/
def loopCharge {S:SignTest} (R:KnownRootComplexity S) (op:Budget) : Budget :=
  (Xb+1)*(Xb+1)*(Xb+1)*(.comp op (commonOps*(commonLeafBound R+1)+1))

def queryTimeBound {S:SignTest} (R:KnownRootComplexity S) (op:Budget) : Budget :=
  (1+3*Xb+Xb*Xb)*eachExprCostBound R op+Xb*rootStepsBound R+loopCharge R op

def queryCharge {S:SignTest} (R:KnownRootComplexity S) (op:Budget)
    {m k:ℕ} (x:QV (m+k)) (a:QV m) (B H:ℕ) : ℕ :=
  let s:=m+k+B+H
  let t:ℚ:=((scanPieces S x a).map Prod.snd).getD 0
  queryArithmeticCost R op x a t s+rootScanCost R x a+(loopCharge R op).eval s

theorem queryCharge_bound {S:SignTest} (R:KnownRootComplexity S) (op:Budget)
    {m k B H:ℕ} {x:QV (m+k)} {a:QV m} (hx:∀ j,Fits (x j) B) (ha:∀ i,Fits (a i) H) :
    queryCharge R op x a B H  ≤  (queryTimeBound R op).eval (m+k+B+H) := by
  unfold queryCharge
  dsimp only
  have h1:=queryArithmeticCost_bound R op (s:=m+k+B+H) (by omega) x a (((scanPieces S x a).map Prod.snd).getD 0)
  have h2:=rootScanCost_bound R hx ha (s:=m+k+B+H) (by omega) (by omega) (by omega)
  simp only [queryTimeBound,ev_add,ev_mul,ev_X,ev_1,ev_3]
  omega

def actualOracle {S:SignTest} (R:KnownRootComplexity S) (op:Budget)
    {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:2  ≤  k)
    (hKS:KnownKS (show 0<k by omega) x) (B:ℕ) : StrongOracle (K x) where
  run a:=toStrong (separation hx hk hKS S a)
  charge a H:=queryCharge R op x a B H

lemma actualOracle_poly {S:SignTest} (R:KnownRootComplexity S) (op:Budget)
    {m k B L:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:2  ≤  k)
    (hKS:KnownKS (show 0<k by omega) x) (hxB:∀ j,Fits (x j) B) (hL:k+B ≤ L)
    (a:QV m) (H:ℕ) (ha:∀ i,Fits (a i) H) :
    ((actualOracle R op hx hk hKS B).run a).fit ((sepBound R).eval (m+L+H)) ∧
    (actualOracle R op hx hk hKS B).charge a H ≤ (queryTimeBound R op).eval (m+L+H) := by
  constructor
  · change (toStrong (separation hx hk hKS S a)).fit _
    rw [toStrong_fit]
    exact separation_bit_bound R hx hk hKS hxB ha (by omega) (by omega) (by omega)
  · apply (queryCharge_bound R op hxB ha).trans
    exact (queryTimeBound R op).monotone (by omega)

def invDataBound (I:KnownInverse) : Budget := .comp I.outputBits (Xb+dBound)
def prepDataBound (I:KnownInverse) : Budget :=
    centerBound+dyBound+Xb+invDataBound I+1+Xb+1

lemma invEntries_bound (I:KnownInverse) {m k B s:ℕ} {x:QV (m+k)} (hx:StrictMono x)
    (hk:0<k) (hxB:∀ j,Fits (x j) B) (hn:m+k ≤ s) (hB:B ≤ s) :
    ∀ i j,Fits (invT x i j) ((invDataBound I).eval s) := by
  intro i j
  have hdet:((M x).transpose).det≠0:=by rw [Matrix.det_transpose]; exact M_det_ne_zero hx hk
  have hfit:∀ u v,Fits ((M x).transpose u v) (dBits (m+k) B):=fun u v=>fits_D hxB v (left u)
  have h:=I.fits_inverse m ((M x).transpose) (dBits (m+k) B) hdet hfit i j
  apply h.mono
  simp [invDataBound]
  exact I.outputBits.monotone (Nat.add_le_add (by omega) (dBits_le hn hB))

lemma dataBound_ge (I:KnownInverse) (s:ℕ) : s ≤ (prepDataBound I).eval s := by
  simp [prepDataBound]
  omega

lemma prep_encoding (I:KnownInverse) {m k B:ℕ} {x:QV (m+k)} (hx:StrictMono x)
    (hk:0<k) {y:QV (m+k)} (hxB:∀ j,Fits (x j) B) (hyB:∀ j,Fits (y j) B) :
    encoding (centerq x) (objQ x y) (rhoq x) (Rq x) ((prepDataBound I).eval (m+k+B)) := by
  let s:=m+k+B
  have hn:m+k ≤ s:=by dsimp [s]; omega
  have hB:B ≤ s:=by dsimp [s]; omega
  have hm:m ≤ s:=by omega
  have hco:=centerBits_le hm hn hB
  have hR:=fits_Rq (invEntries_bound I hx hk hxB hn hB)
  have hD:=dyBits_le hn hB hB
  have hc:(centerBound).eval s ≤ (prepDataBound I).eval s:=by simp [prepDataBound]; omega
  have hd:dyBound.eval s ≤ (prepDataBound I).eval s:=by simp [prepDataBound]; omega
  have hr:m+(invDataBound I).eval s+1 ≤ (prepDataBound I).eval s:=by simp [prepDataBound]; omega
  exact ⟨fun i=>(fits_centerq hxB i).mono (hco.trans hc),
    fun i=>((fits_qmv (D x) y (fits_D hxB) hyB i).neg).mono (hD.trans hd),
    (fits_rhoq hxB).mono (Nat.le_succ _ |>.trans (hco.trans hc)),
    hR.mono hr⟩

def optValue {S:SignTest} (R:KnownRootComplexity S) (op:Budget) (G:KnownGLS)
    {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hm:0<m) (hk:2  ≤  k)
    (hKS:KnownKS (show 0<k by omega) x) (B:ℕ) (y:QV (m+k)) (s:ℕ) : ℚ :=
  G.optimize m (K x) (centerq x) (rhoq x) (Rq x) (objQ x y)
    (actualOracle R op hx hk hKS B) s

def optTime {S:SignTest} (R:KnownRootComplexity S) (op:Budget) (G:KnownGLS)
    {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:2  ≤  k)
    (hKS:KnownKS (show 0<k by omega) x) (B:ℕ) (y:QV (m+k)) (s:ℕ) : ℕ :=
  G.bitSteps m (K x) (centerq x) (rhoq x) (Rq x) (objQ x y)
    (actualOracle R op hx hk hKS B) s

lemma optValue_fits {S:SignTest} (R:KnownRootComplexity S) (op:Budget) (G:KnownGLS)
    {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hm:0<m) (hk:2 ≤ k)
    (hKS:KnownKS (show 0<k by omega) x) (B:ℕ) (y:QV (m+k)) (s:ℕ) :
    Fits (optValue R op G hx hm hk hKS B y s) (optTime R op G hx hk hKS B y s+1) :=
  G.output_size _ _ _ _ _ _ _ _

/-- The main nontrivial case: the actual explicit normalized spline
separation oracle and generic convex optimization theorem give exactly
the vertical distance to arbitrary dyadic accuracy. -/
theorem approx_optValue {S:SignTest} (R:KnownRootComplexity S) (op:Budget) (G:KnownGLS)
    {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hm:0<m) (hk:2  ≤  k)
    (hKS:KnownKS (show 0<k by omega) x) (B:ℕ) (y:QV (m+k)) (s:ℕ) :
    |((optValue R op G hx hm hk hKS B y s:ℚ):ℝ)-delta k x (rvec y)| ≤ (2:ℝ)⁻¹^s := by
  obtain ⟨a,ha,hval,hmax⟩:=distance_max hx hKS (rvec y)
  have hA:dot (rvec (objQ x y)) a=delta k x (rvec y):=(objQ_real x y a).trans hval
  have hmax':∀ w∈K x,dot (rvec (objQ x y)) w ≤ dot (rvec (objQ x y)) a:=by
    intro w hw; rw [objQ_real,objQ_real]; exact hmax w hw
  have h:=G.correct m (K x) (centerq x) (rhoq x) (Rq x) (objQ x y)
    (actualOracle R op hx hk hKS B) s hm (wellBounded_K hx hm hKS) a ha hmax'
  rwa [hA] at h

/-- Uniform polynomial in total data magnitude bound and precision parameter.
The optimizer's oracle budget is proved before invoking the generic GLS
complexity guarantee; the target algorithm is not a hypothesis. -/
theorem uniform_optTime {S:SignTest} (R:KnownRootComplexity S) (op:Budget)
    (I:KnownInverse) (G:KnownGLS) :
    ∃ P:Budget,∀ m k (x y:QV (m+k)) (B s:ℕ) (hx:StrictMono x) (hm:0<m) (hk:2  ≤  k)
      (hKS:KnownKS (show 0<k by omega) x),
      (∀ j,Fits (x j) B)→(∀ j,Fits (y j) B)→
      optTime R op G hx hk hKS B y s ≤ P.eval (m+k+B+s) := by
  obtain ⟨P,hP⟩:=G.complexity (sepBound R) (queryTimeBound R op)
  refine ⟨.comp P (Xb+prepDataBound I+Xb),?_⟩
  intro m k x y B s hx hm hk hKS hxB hyB
  let L:=(prepDataBound I).eval (m+k+B)
  have hL:k+B ≤ L:=(show k+B ≤ m+k+B by omega).trans (dataBound_ge I _)
  have h:=hP m (K x) (centerq x) (rhoq x) (Rq x) (objQ x y) (actualOracle R op hx hk hKS B)
    L s hm (wellBounded_K hx hm hKS) (prep_encoding I hx (show 0<k by omega) hxB hyB)
    (fun a H ha=>actualOracle_poly R op hx hk hKS hxB hL a H ha)
  apply h.trans
  simp only [ev_comp,ev_add,ev_X]
  apply P.monotone
  have hM: L ≤ (prepDataBound I).eval (m+k+B+s):=
    (prepDataBound I).monotone (by omega)
  omega

#print axioms wellBounded_K
#print axioms approx_optValue
#print axioms uniform_optTime
end CMP

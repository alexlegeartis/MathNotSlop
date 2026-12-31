import Body
import Piecewise
import Bits
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Finset Polynomial Classical
open scoped BigOperators
namespace CMP

def qdot {n:ℕ} (v w:QV n) : ℚ := ∑ j,v j*w j
def qmv {m n:ℕ} (D:Fin m→Fin n→ℚ) (v:QV n) : QV m := fun i=>qdot (D i) v
def qtv {m n:ℕ} (D:Fin m→Fin n→ℚ) (a:QV m) : QV n := fun j=>∑ i,D i j*a i
def ql1 {n:ℕ} (v:QV n) : ℚ := ∑ j,|v j|
def qsgn (q:ℚ) : ℚ := if q<0 then -1 else if 0<q then 1 else 0
def qspline {m k:ℕ} (x:QV (m+k)) (t:ℚ) : QV m :=
  qmv (D x) (fun j=>max (x j-t) 0 ^ (k-1))

lemma qdot_cast {n:ℕ} (v w:QV n) : (qdot v w:ℝ)=dot (rvec v) (rvec w) := by
  unfold qdot dot rvec
  push_cast
  rfl
lemma qmv_cast {m n:ℕ} (D:Fin m→Fin n→ℚ) (v:QV n) :
    rvec (qmv D v)=mv (fun i j=>(D i j:ℝ)) (rvec v) := by
  funext i; exact qdot_cast (D i) v
lemma qtv_cast {m n:ℕ} (D:Fin m→Fin n→ℚ) (a:QV m) :
    rvec (qtv D a)=tv (fun i j=>(D i j:ℝ)) (rvec a) := by
  funext j
  unfold rvec qtv tv; push_cast; rfl
lemma ql1_cast {n:ℕ} (v:QV n) : (ql1 v:ℝ)=l1 (rvec v) := by
  unfold ql1 l1 rvec; push_cast; rfl
lemma qspline_cast {m k:ℕ} (x:QV (m+k)) (t:ℚ) :
    rvec (qspline x t)=spline x (t:ℝ) := by
  rw [qspline,qmv_cast,spline]
  congr 1
  funext j
  unfold rvec trunc
  push_cast
  simp
lemma qsgn_cast (q:ℚ) : (qsgn q:ℝ)=sgn (q:ℝ) := by
  unfold qsgn sgn
  split_ifs <;> push_cast <;> simp_all <;> linarith

lemma dot_neg_right {n:ℕ} (a b:V n) : dot a (-b) = -dot a b := by
  unfold dot
  simp [mul_neg,Finset.sum_neg_distrib]

structure SepCertificate {m k:ℕ} (x:QV (m+k)) (a:QV m) where
  normal : QV m
  beta : ℚ
  valid : ∀ b∈K x, dot (rvec normal) b  ≤  (beta:ℝ)
  strict : (beta:ℝ)<dot (rvec normal) (rvec a)

def signVec {m k:ℕ} (x:QV (m+k)) (a:QV m) : QV (m+k) :=
  fun j=>qsgn (qtv (D x) a j)

lemma rvec_signVec {m k:ℕ} (x:QV (m+k)) (a:QV m) :
    rvec (signVec x a)=(fun j=>sgn (tv (rmat (D x)) (rvec a) j)) := by
  funext j
  unfold rvec signVec
  rw [qsgn_cast]
  congr 1
  exact congrFun (qtv_cast (D x) a) j

/-- The exact rational separating hyperplane for a violated dual l1 bound. -/
def l1Certificate {m k:ℕ} (x:QV (m+k)) (a:QV m)
    (h:1<ql1 (qtv (D x) a)) : SepCertificate x a where
  normal:=qmv (D x) (signVec x a)
  beta:=1
  valid:=by
    intro b hb
    rw [qmv_cast,dot_comm,←transpose_dot]
    norm_num only [Rat.cast_one]
    change dot (tv (rmat (D x)) b) (rvec (signVec x a))  ≤  1
    have hn:‖rvec (signVec x a)‖  ≤  1 := by rw [rvec_signVec]; exact sign_norm _
    calc
      _   ≤   |dot (tv (rmat (D x)) b) (rvec (signVec x a))|:=le_abs_self _
      _   ≤   l1 (tv (rmat (D x)) b)*‖rvec (signVec x a)‖:=dot_abs_bound _ _
      _   ≤   1 := by
        have h1:=mul_le_mul_of_nonneg_left hn (l1_nonneg (tv (rmat (D x)) b))
        simpa using h1.trans (by simpa using hb.2)
  strict:=by
    rw [qmv_cast,dot_comm,←transpose_dot]
    norm_num only [Rat.cast_one]
    change 1<dot (tv (rmat (D x)) (rvec a)) (rvec (signVec x a))
    rw [rvec_signVec,dot_sign]
    rw [←show rvec (qtv (D x) a)=tv (rmat (D x)) (rvec a) from qtv_cast _ _,←ql1_cast]
    exact_mod_cast h

/-- The exact rational separating hyperplane at a negative spline evaluation. -/
def splineCertificate {m k:ℕ} (x:QV (m+k)) (a:QV m) (t:ℚ)
    (h:dot (rvec a) (spline x (t:ℝ))<0) : SepCertificate x a where
  normal:=fun i=>-qspline x t i
  beta:=0
  valid:=by
    intro b hb
    have he:rvec (fun i=>-qspline x t i) = -spline x (t:ℝ):=by
      funext i; change ((-qspline x t i:ℚ):ℝ)=_
      push_cast; exact congrArg Neg.neg (congrFun (qspline_cast x t) i)
    rw [he,dot_comm,dot_neg_right]
    simpa using hb.1 (t:ℝ)
  strict:=by
    have he:rvec (fun i=>-qspline x t i) = -spline x (t:ℝ):=by
      funext i; change ((-qspline x t i:ℚ):ℝ)=_
      push_cast; exact congrArg Neg.neg (congrFun (qspline_cast x t) i)
    rw [he,dot_comm,dot_neg_right]
    simpa using neg_pos.mpr h

/-- Known exact univariate rational polynomial sign-witness subroutine, typed
independently of the interpolation problem. Root isolation and sampling give
an exact rational witness when a polynomial is negative on a closed rational
interval. The complexity contract is specified separately. -/
structure SignTest where
  run : ℚ[X]→ℚ→ℚ→Option ℚ
  none_iff : ∀ p a b, a  ≤  b → (run p a b=none ↔
    ∀ t∈Set.Icc (a:ℝ) (b:ℝ),0  ≤  p.eval₂ (algebraMap ℚ ℝ) t)
  witness : ∀ p a b t, a  ≤  b → run p a b=some t→
    t∈Set.Icc a b ∧ p.eval t<0

lemma eval_cast (p:ℚ[X]) (t:ℚ) :
    ((p.eval t:ℚ):ℝ)=p.eval₂ (algebraMap ℚ ℝ) (t:ℝ) := by
  simpa using (Polynomial.eval₂_at_apply (p:=p) (algebraMap ℚ ℝ) t).symm

def testPiece {m k:ℕ} (S:SignTest) (x:QV (m+k)) (a:QV m) (l:Fin (m+k-1)) :=
  S.run (piece x a l) (x (loNode l)) (x (hiNode l))

lemma pieceWitness {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:2  ≤  k)
    (S:SignTest) (a:QV m) (l:Fin (m+k-1)) (t:ℚ)
    (h:testPiece S x a l=some t) :
    dot (rvec a) (spline x (t:ℝ))<0 := by
  have horder:loNode l  ≤  hiNode l:=by change (l:ℕ)  ≤  (l:ℕ)+1; omega
  obtain ⟨ht,hval⟩:=S.witness _ _ _ _ (hx.monotone horder) h
  have htR:(t:ℝ)∈Set.Icc (x (loNode l):ℝ) (x (hiNode l):ℝ):=by
    exact ⟨by exact_mod_cast ht.1,by exact_mod_cast ht.2⟩
  rw [←eval_piece hx hk a htR,←eval_cast]
  exact_mod_cast hval

lemma noPiece_iff {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:2  ≤  k)
    (hKS:KnownKS (show 0<k by omega) x) (S:SignTest) (a:QV m) :
    (∀ l:Fin (m+k-1),testPiece S x a l=none) ↔ rvec a∈Acone x := by
  rw [piecewise_nonneg_iff hx hk hKS]
  constructor
  · intro h l
    have horder:loNode l  ≤  hiNode l:=by change (l:ℕ)  ≤  (l:ℕ)+1; omega
    exact (S.none_iff _ _ _ (hx.monotone horder)).mp (h l)
  · intro h l
    have horder:loNode l  ≤  hiNode l:=by change (l:ℕ)  ≤  (l:ℕ)+1; omega
    exact (S.none_iff _ _ _ (hx.monotone horder)).mpr (h l)

inductive SepAnswer {m k:ℕ} (x:QV (m+k)) (a:QV m) where
  | inside : rvec a∈K x → SepAnswer x a
  | outside : SepCertificate x a → SepAnswer x a

/-- Ordered bounded scan. No unbounded choice or search is used by the
algorithm: the list contains exactly the n-1 consecutive knot intervals. -/
def scanPieces {m k:ℕ} (S:SignTest) (x:QV (m+k)) (a:QV m) :
    Option (Fin (m+k-1) × ℚ) :=
  (List.finRange (m+k-1)).findSome? (fun l=>(testPiece S x a l).map (fun t=>(l,t)))

lemma scan_none {m k:ℕ} (S:SignTest) (x:QV (m+k)) (a:QV m)
    (h:scanPieces S x a=none) :
    ∀ l:Fin (m+k-1),testPiece S x a l=none := by
  intro l
  have hh:=List.findSome?_eq_none_iff.mp h l (by simp)
  simpa using hh

lemma scan_some {m k:ℕ} (S:SignTest) (x:QV (m+k)) (a:QV m)
    {l:Fin (m+k-1)} {t:ℚ} (h:scanPieces S x a=some (l,t)) :
    testPiece S x a l=some t := by
  obtain ⟨i,hi,hval⟩:=List.exists_of_findSome?_eq_some h
  cases he:testPiece S x a i with
  | none=>simp [he] at hval
  | some u=>
    simp [he] at hval
    obtain ⟨rfl,rfl⟩:=hval
    exact he

/-- First test the exact l1 bound, otherwise scan at most n-1 rational
polynomial sign tests. This construction proves the oracle's logical
contract, with no assumption of an interpolation separation oracle. -/
def separation {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:2  ≤  k)
    (hKS:KnownKS (show 0<k by omega) x) (S:SignTest) (a:QV m) : SepAnswer x a :=
  if hl:1<ql1 (qtv (D x) a) then .outside (l1Certificate x a hl)
  else match hs:scanPieces S x a with
  | none=>.inside ⟨(noPiece_iff hx hk hKS S a).mp (scan_none S x a hs),by
      rw [←show rvec (qtv (D x) a)=tv (rmat (D x)) (rvec a) from qtv_cast _ _,←ql1_cast]
      exact_mod_cast le_of_not_gt hl⟩
  | some (l,t)=>.outside (splineCertificate x a t (pieceWitness hx hk S a l t (scan_some S x a hs)))

#print axioms separation
end CMP

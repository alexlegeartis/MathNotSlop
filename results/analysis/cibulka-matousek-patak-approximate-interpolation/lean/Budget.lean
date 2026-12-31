import Sizes
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset Set Polynomial Classical
open scoped BigOperators
namespace CMP

/-- Nonnegative univariate polynomials as explicit arithmetic expressions.
Composition below is polynomial composition, not an unbounded iteration. -/
inductive Budget where
  | c : ℕ → Budget
  | X : Budget
  | add : Budget → Budget → Budget
  | mul : Budget → Budget → Budget
  | comp : Budget → Budget → Budget
deriving Inhabited

def Budget.eval : Budget→ℕ→ℕ
  | .c v,_=>v
  | .X,n=>n
  | .add p q,n=>p.eval n+q.eval n
  | .mul p q,n=>p.eval n*q.eval n
  | .comp p q,n=>p.eval (q.eval n)

instance : Add Budget:=⟨.add⟩
instance : Mul Budget:=⟨.mul⟩
instance (n:ℕ) : OfNat Budget n:=⟨.c n⟩
local notation "Xb" => Budget.X
@[simp] lemma ev_X (n:ℕ):(Budget.X).eval n=n:=rfl
@[simp] lemma ev_c (v n:ℕ):(Budget.c v).eval n=v:=rfl
@[simp] lemma ev_add (p q:Budget) (n:ℕ):(p+q).eval n=p.eval n+q.eval n:=rfl
@[simp] lemma ev_mul (p q:Budget) (n:ℕ):(p*q).eval n=p.eval n*q.eval n:=rfl
@[simp] lemma ev_comp (p q:Budget) (n:ℕ):(.comp p q:Budget).eval n=p.eval (q.eval n):=rfl
@[simp] lemma ev_num (v n:ℕ):((OfNat.ofNat v):Budget).eval n=v:=rfl

@[simp] lemma ev_0 (s:ℕ) : (0:Budget).eval s=0:=rfl
@[simp] lemma ev_1 (s:ℕ) : (1:Budget).eval s=1:=rfl
@[simp] lemma ev_2 (s:ℕ) : (2:Budget).eval s=2:=rfl
@[simp] lemma ev_3 (s:ℕ) : (3:Budget).eval s=3:=rfl
@[simp] lemma ev_4 (s:ℕ) : (4:Budget).eval s=4:=rfl
@[simp] lemma ev_5 (s:ℕ) : (5:Budget).eval s=5:=rfl
@[simp] lemma ev_6 (s:ℕ) : (6:Budget).eval s=6:=rfl
@[simp] lemma ev_7 (s:ℕ) : (7:Budget).eval s=7:=rfl
@[simp] lemma ev_8 (s:ℕ) : (8:Budget).eval s=8:=rfl
@[simp] lemma ev_9 (s:ℕ) : (9:Budget).eval s=9:=rfl
@[simp] lemma ev_10 (s:ℕ) : (10:Budget).eval s=10:=rfl

def Budget.toPolynomial : Budget→ℕ[X]
  | .c v=>Polynomial.C v
  | .X=>Polynomial.X
  | .add p q=>p.toPolynomial+q.toPolynomial
  | .mul p q=>p.toPolynomial*q.toPolynomial
  | .comp p q=>p.toPolynomial.comp q.toPolynomial

lemma Budget.polynomial_eval (p:Budget) (n:ℕ) : p.toPolynomial.eval n=p.eval n := by
  induction p generalizing n with
  | c v=>simp [Budget.toPolynomial,Budget.eval]
  | X=>simp [Budget.toPolynomial,Budget.eval]
  | add p q ihp ihq=>simp [Budget.toPolynomial,Budget.eval,ihp,ihq]
  | mul p q ihp ihq=>simp [Budget.toPolynomial,Budget.eval,ihp,ihq]
  | comp p q ihp ihq=>
    simp [Budget.toPolynomial,Budget.eval,Polynomial.eval_comp,ihp,ihq]

lemma Budget.monotone (p:Budget) : Monotone p.eval := by
  induction p with
  | c v=>intro a b h; rfl
  | X=>exact monotone_id
  | add p q hp hq=>intro a b h; exact Nat.add_le_add (hp h) (hq h)
  | mul p q hp hq=>intro a b h; exact Nat.mul_le_mul (hp h) (hq h)
  | comp p q hp hq=>exact hp.comp hq

def dBound : Budget := (Xb+1)*(2*Xb+1)
def uBound : Budget := Xb*(Xb*(dBound+1)+1)+1
def rhoBound : Budget := uBound+2
def centerBound : Budget := rhoBound+1
def dyBound : Budget := Xb*(dBound+Xb+1)
def pieceBound : Budget := Xb*(Xb*(Xb+dBound+(Xb*Xb+Xb)+1)+1)
def rootInputBound : Budget := Xb+pieceBound+Xb

lemma dBits_le {n B s:ℕ} (hn:n  ≤  s) (hB:B  ≤  s) : dBits n B  ≤  dBound.eval s := by
  simp [dBits,dBound]
  gcongr <;> simp
lemma uBits_le {m n B s:ℕ} (hm:m  ≤  s) (hn:n  ≤  s) (hB:B  ≤  s) :
    uBits m n B  ≤  uBound.eval s := by
  have h:=dBits_le hn hB
  simp only [uBits,uBound,ev_X,ev_add,ev_mul,ev_num]
  exact Nat.add_le_add_right (Nat.mul_le_mul hm (Nat.add_le_add_right (Nat.mul_le_mul hn (Nat.add_le_add_right h 1)) 1)) 1
lemma centerBits_le {m n B s:ℕ} (hm:m  ≤  s) (hn:n  ≤  s) (hB:B  ≤  s) :
    rhoBits m n B+1  ≤  centerBound.eval s := by
  simpa [rhoBits,centerBound,rhoBound] using Nat.add_le_add_right (Nat.add_le_add_right (uBits_le hm hn hB) 2) 1
lemma dyBits_le {n B C s:ℕ} (hn:n  ≤  s) (hB:B  ≤  s) (hC:C  ≤  s) :
    n*(dBits n B+C+1)  ≤  dyBound.eval s := by
  have h:=dBits_le hn hB
  simp [dyBound]
  gcongr <;> simp
lemma pieceBits_le {m k B C s:ℕ} (hn:m+k  ≤  s) (hB:B  ≤  s) (hC:C  ≤  s) :
    pieceBits m k B C  ≤  pieceBound.eval s := by
  have hm:m  ≤  s:=by omega
  have hk:k-1  ≤  s:=by omega
  have hd:=dBits_le hn hB
  simp [pieceBits,pieceBound]
  gcongr <;> simp

/-- The established polynomial-time univariate sign-isolation algorithm,
Emiris–Mourrain–Tsigaridas (2008), combined with rational endpoint factors
and sample selection. The hypotheses specify actual input bounds and
rational negative samples, rather than an interpolation oracle. -/
structure KnownRootComplexity (S:SignTest) where
  sampleBits : Budget
  bitSteps : Budget
  evaluationSteps : ℚ[X]→ℚ→ℚ→ℕ
  cost_bound : ∀ p a b H, p.natDegree ≤ H → Fits a H → Fits b H →
    (∀ r,Fits (p.coeff r) H) → evaluationSteps p a b ≤ bitSteps.eval H
  witness_bound : ∀ p a b H t, p.natDegree ≤ H → Fits a H → Fits b H →
    (∀ r,Fits (p.coeff r) H) → S.run p a b=some t→Fits t (sampleBits.eval H)

def sampleBound {S:SignTest} (C:KnownRootComplexity S) : Budget :=
  .comp C.sampleBits rootInputBound
def rootStepsBound {S:SignTest} (C:KnownRootComplexity S) : Budget :=
  .comp C.bitSteps rootInputBound

lemma root_inputs {m k B Cb s:ℕ} {x:QV (m+k)} (hx:∀ j,Fits (x j) B)
    {a:QV m} (ha:∀ i,Fits (a i) Cb) (hn:m+k ≤ s) (hB:B ≤ s) (hC:Cb ≤ s)
    (l:Fin (m+k-1)) :
    (piece x a l).natDegree ≤ rootInputBound.eval s ∧
    Fits (x (loNode l)) (rootInputBound.eval s) ∧
    Fits (x (hiNode l)) (rootInputBound.eval s) ∧
    ∀ r,Fits ((piece x a l).coeff r) (rootInputBound.eval s) := by
  have hdeg:k-1 ≤ s:=by omega
  have hsize:=pieceBits_le hn hB hC
  have hs:s ≤ rootInputBound.eval s:=by simp [rootInputBound] <;> omega
  have hp:pieceBound.eval s ≤ rootInputBound.eval s:=by simp [rootInputBound] <;> omega
  exact ⟨(natDegree_piece x a l).trans (hdeg.trans hs),
    (hx _).mono (hB.trans hs),(hx _).mono (hB.trans hs),
    fun r=>(fits_piece_coeff hx ha l r).mono (hsize.trans hp)⟩

theorem rational_sample_bit_bound {S:SignTest} (R:KnownRootComplexity S)
    {m k B C s:ℕ} {x:QV (m+k)} (hx:∀ j,Fits (x j) B) {a:QV m} (ha:∀ i,Fits (a i) C)
    (hn:m+k ≤ s) (hB:B ≤ s) (hC:C ≤ s) (l:Fin (m+k-1)) {t:ℚ}
    (ht:testPiece S x a l=some t) : Fits t ((sampleBound R).eval s) := by
  obtain ⟨hd,hl,hh,hp⟩:=root_inputs hx ha hn hB hC l
  exact R.witness_bound _ _ _ _ _ hd hl hh hp ht

def sepBound {S:SignTest} (R:KnownRootComplexity S) : Budget :=
  Xb*(dBound+Xb*(Xb+sampleBound R+1)+1)+1

lemma fits_sign_normal_bound {S:SignTest} (R:KnownRootComplexity S)
    {m k B s:ℕ} {x:QV (m+k)} (hx:∀ j,Fits (x j) B)
    (hn:m+k ≤ s) (hB:B ≤ s) (a:QV m) (i:Fin m) :
    Fits (qmv (D x) (signVec x a) i) ((sepBound R).eval s) := by
  apply (fits_sign_separator hx a i).mono
  have hd:=dBits_le hn hB
  simp [sepBound]
  calc
    (m+k)*(dBits (m+k) B+1)  ≤  s*(dBound.eval s+1) := by gcongr
    _ ≤ _ := by
      exact (Nat.mul_le_mul_left s (show dBound.eval s+1≤dBound.eval s+s*(s+(sampleBound R).eval s+1)+1 by omega)).trans (Nat.le_succ _)

lemma fits_spline_normal_bound {S:SignTest} (R:KnownRootComplexity S)
    {m k B s:ℕ} {x:QV (m+k)} (hx:∀ j,Fits (x j) B)
    (hn:m+k ≤ s) (hB:B ≤ s) {t:ℚ} (ht:Fits t ((sampleBound R).eval s))
    (i:Fin m) : Fits (-qspline x t i) ((sepBound R).eval s) := by
  apply ((fits_qspline hx ht i).neg).mono
  have hd:=dBits_le hn hB
  have hk:k-1 ≤ s:=by omega
  simp [sepBound]
  have h:(m+k)*(dBits (m+k) B+(k-1)*(B+(sampleBound R).eval s+1)+1)  ≤ 
      s*(dBound.eval s+s*(s+(sampleBound R).eval s+1)+1):=by gcongr
  exact h.trans (Nat.le_succ _)

def AnswerBits {m k:ℕ} {x:QV (m+k)} {a:QV m} (ans:SepAnswer x a) (L:ℕ) : Prop :=
  match ans with
  | .inside _=>True
  | .outside cert=>(∀ i,Fits (cert.normal i) L)∧Fits cert.beta L

theorem separation_bit_bound {S:SignTest} (R:KnownRootComplexity S)
    {m k B C s:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:2 ≤ k)
    (hKS:KnownKS (show 0<k by omega) x)
    (hxB:∀ j,Fits (x j) B) {a:QV m} (ha:∀ i,Fits (a i) C)
    (hn:m+k ≤ s) (hB:B ≤ s) (hC:C ≤ s) :
    AnswerBits (separation hx hk hKS S a) ((sepBound R).eval s) := by
  unfold separation
  split
  · exact ⟨fun i=>fits_sign_normal_bound R hxB hn hB a i,fits_one.mono (Nat.zero_le _)⟩
  · split
    · exact trivial
    · rename_i l t hscan
      have ht:=scan_some S x a hscan
      have hf:=rational_sample_bit_bound R hxB ha hn hB hC l ht
      exact ⟨fun i=>fits_spline_normal_bound R hxB hn hB hf i,fits_zero.mono (Nat.zero_le _)⟩

/-- Exact per-piece upper budget for all root-isolation calls. List length
is n−1; sum cost dominates any returned prefix of the list. -/
def rootScanCost {S:SignTest} (R:KnownRootComplexity S) {m k:ℕ} (x:QV (m+k)) (a:QV m) : ℕ :=
    ∑ l:Fin (m+k-1),R.evaluationSteps (piece x a l) (x (loNode l)) (x (hiNode l))

theorem rootScanCost_bound {S:SignTest} (R:KnownRootComplexity S)
    {m k B C s:ℕ} {x:QV (m+k)} (hx:∀ j,Fits (x j) B) {a:QV m} (ha:∀ i,Fits (a i) C)
    (hn:m+k ≤ s) (hB:B ≤ s) (hC:C ≤ s) :
    rootScanCost R x a  ≤  s*(rootStepsBound R).eval s := by
  unfold rootScanCost
  calc
    _  ≤  ∑ _l:Fin (m+k-1),(rootStepsBound R).eval s := by
      apply Finset.sum_le_sum
      intro l hl
      obtain ⟨hd,hlo,hhi,hp⟩:=root_inputs hx ha hn hB hC l
      exact R.cost_bound _ _ _ _ hd hlo hhi hp
    _ = (m+k-1)*(rootStepsBound R).eval s:=by simp
    _  ≤  _ := Nat.mul_le_mul_right _ (by omega)

#print axioms separation_bit_bound
#print axioms rootScanCost_bound
end CMP

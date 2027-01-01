import Graph
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
open Filter Set Finset TopologicalSpace
open scoped Topology BigOperators lp
namespace Barnes

-- Explicit classical analytic Wiener-algebra model (not a representation
-- or counterexample premise). The coefficient bijection specifies exactly
-- all absolutely summable complex Taylor series, their algebra structure,
-- their norm, and coefficient conjugation.
structure Wiener where
  A : Type
  [ring : NormedCommRing A]
  [normOne : NormOneClass A]
  [alg : NormedAlgebra ℂ A]
  [complete : CompleteSpace A]
  [separable : SeparableSpace A]
  [starRing : StarRing A]
  [starModule : StarModule ℂ A]
  coef : A→ℕ→ℂ
  coef_inj : Function.Injective coef
  summable : ∀ f, Summable (fun n=>‖coef f n‖)
  onto : ∀ c:ℕ→ℂ, Summable (fun n=>‖c n‖)→∃ f:A,coef f=c
  norm_eq : ∀ f,‖f‖=∑' n,‖coef f n‖
  coef_zero : ∀ n,coef 0 n=0
  coef_one : ∀ n,coef 1 n=if n=0 then 1 else 0
  coef_add : ∀ f g n,coef (f+g) n=coef f n+coef g n
  coef_smul : ∀ c:ℂ,∀ f n,coef (c•f) n=c*coef f n
  coef_mul : ∀ f g n,coef (f*g) n=∑ ij∈antidiagonal n,coef f ij.1*coef g ij.2
  coef_star : ∀ f n,coef (star f) n=star (coef f n)

attribute [instance] Wiener.ring Wiener.normOne Wiener.alg Wiener.complete Wiener.separable Wiener.starRing Wiener.starModule

-- Established existence of the classical Wiener algebra with this exact
-- coefficient realization. No assumptions about representations in this prior.
def WienerPrior : Prop := Nonempty Wiener

lemma Wiener.star_norm (w:Wiener) (f:w.A):‖star f‖=‖f‖:=by
  simp_rw [w.norm_eq,w.coef_star,norm_star]

def delta (j:ℕ):ℕ→ℂ:=fun n=>if n=j then 1 else 0
lemma delta_summable (j:ℕ):Summable (fun n=>‖delta j n‖):=summable_of_ne_finset_zero (s:={j}) (fun n hn=>by simp [delta,show n≠j by simpa using hn])
def generator (w:Wiener):w.A:=(w.onto (delta 1) (delta_summable 1)).choose
lemma coef_generator (w:Wiener):w.coef (generator w)=delta 1:=(w.onto (delta 1) (delta_summable 1)).choose_spec
lemma gen_norm (w:Wiener):‖generator w‖=1:=by
  rw [w.norm_eq,coef_generator,tsum_eq_single 1]
  · simp [delta]
  · intro j h; simp [delta,h]
lemma gen_star (w:Wiener):star (generator w)=generator w:=by
  apply w.coef_inj; funext n; rw [w.coef_star,coef_generator]; by_cases h:n=1 <;> simp [delta,h]

section Eval
variable {R:Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℂ R] [CompleteSpace R]

def evalSeq (T:R) (c:ℕ→ℂ):R:=∑' n,c n • T^n
lemma term_bound {T:R} (hT:‖T‖≤1) (c:ℕ→ℂ) (n:ℕ):‖c n • T^n‖≤‖c n‖:=by
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((norm_pow_le T n).trans (pow_le_one₀ (norm_nonneg _) hT))
lemma eval_summable_norm {T:R} (hT:‖T‖≤1) {c:ℕ→ℂ} (hc:Summable (fun n=>‖c n‖)):
    Summable (fun n=>‖c n • T^n‖):=Summable.of_nonneg_of_le (fun n=>norm_nonneg _) (term_bound hT c) hc
lemma eval_summable {T:R} (hT:‖T‖≤1) {c:ℕ→ℂ} (hc:Summable (fun n=>‖c n‖)):
    Summable (fun n=>c n • T^n):=(eval_summable_norm hT hc).of_norm
lemma eval_norm {T:R} (hT:‖T‖≤1) {c:ℕ→ℂ} (hc:Summable (fun n=>‖c n‖)):
    ‖evalSeq T c‖≤∑' n,‖c n‖:=(norm_tsum_le_tsum_norm (eval_summable_norm hT hc)).trans ((eval_summable_norm hT hc).tsum_le_tsum (term_bound hT c) hc)
lemma eval_zero (T:R):evalSeq T (fun _=>0)=0:=by simp [evalSeq]
lemma eval_delta (T:R) (j:ℕ):evalSeq T (delta j)=T^j:=by
  unfold evalSeq; rw [tsum_eq_single j]
  · simp [delta]
  · intro n hn; simp [delta,hn]
lemma eval_add {T:R} (hT:‖T‖≤1) {c d:ℕ→ℂ} (hc:Summable (fun n=>‖c n‖)) (hd:Summable (fun n=>‖d n‖)):
    evalSeq T (fun n=>c n+d n)=evalSeq T c+evalSeq T d:=by
  unfold evalSeq; simp_rw [add_smul]
  exact (eval_summable hT hc).tsum_add (eval_summable hT hd)
lemma eval_smul (T:R) (z:ℂ) (c:ℕ→ℂ):evalSeq T (fun n=>z*c n)=z•evalSeq T c:=by
  unfold evalSeq; simp_rw [mul_smul]; rw [tsum_const_smul'']
lemma eval_mul {T:R} (hT:‖T‖≤1) {c d:ℕ→ℂ} (hc:Summable (fun n=>‖c n‖)) (hd:Summable (fun n=>‖d n‖)):
    evalSeq T (fun n=>∑ ij∈antidiagonal n,c ij.1*d ij.2)=evalSeq T c*evalSeq T d:=by
  unfold evalSeq
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (eval_summable_norm hT hc) (eval_summable_norm hT hd)]
  apply tsum_congr; intro n
  rw [sum_smul]
  apply sum_congr rfl
  intro ij hij
  have H:ij.1+ij.2=n:=(mem_antidiagonal.mp hij)
  rw [smul_mul_smul,←pow_add,H]

def evalAlg (w:Wiener) (T:R) (hT:‖T‖≤1):w.A→ₐ[ℂ]R where
  toFun f:=evalSeq T (w.coef f)
  map_zero':=by
    change evalSeq T (w.coef 0)=0
    rw [show w.coef 0=(fun _=>0) from funext w.coef_zero]; exact eval_zero T
  map_one':=by
    change evalSeq T (w.coef 1)=1
    rw [show w.coef 1=delta 0 from funext w.coef_one,eval_delta,pow_zero]
  map_add' f g:=by
    change evalSeq T (w.coef (f+g))=evalSeq T (w.coef f)+evalSeq T (w.coef g)
    rw [show w.coef (f+g)=(fun n=>w.coef f n+w.coef g n) from funext (w.coef_add f g)]
    exact eval_add hT (w.summable f) (w.summable g)
  map_mul' f g:=by
    change evalSeq T (w.coef (f*g))=evalSeq T (w.coef f)*evalSeq T (w.coef g)
    rw [show w.coef (f*g)=(fun n=>∑ ij∈antidiagonal n,w.coef f ij.1*w.coef g ij.2) from funext (w.coef_mul f g)]
    exact eval_mul hT (w.summable f) (w.summable g)
  commutes' c:=by
    change evalSeq T (w.coef (algebraMap ℂ w.A c))=algebraMap ℂ R c
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    rw [show w.coef (c•1)=(fun n=>c*delta 0 n) from funext (fun n=>by rw [w.coef_smul,w.coef_one]; rfl)]
    rw [eval_smul,eval_delta,pow_zero]
lemma evalAlg_apply (w:Wiener) (T:R) (hT:‖T‖≤1) (f:w.A):evalAlg w T hT f=evalSeq T (w.coef f):=rfl
lemma evalAlg_norm (w:Wiener) (T:R) (hT:‖T‖≤1) (f:w.A):‖evalAlg w T hT f‖≤‖f‖:=by
  rw [evalAlg_apply,w.norm_eq]; exact eval_norm hT (w.summable f)
lemma evalAlg_continuous (w:Wiener) (T:R) (hT:‖T‖≤1):Continuous (evalAlg w T hT):=
  ((evalAlg w T hT).toLinearMap.mkContinuous 1 (fun f=>by simpa using evalAlg_norm w T hT f)).continuous
lemma evalAlg_gen (w:Wiener) (T:R) (hT:‖T‖≤1):evalAlg w T hT (generator w)=T:=by
  rw [evalAlg_apply,coef_generator,eval_delta,pow_one]

def shift (c:ℕ→ℂ) (k:ℕ):ℕ→ℂ:=fun n=>c (n+k)
lemma shift_summable {c:ℕ→ℂ} (hc:Summable (fun n=>‖c n‖)) (k:ℕ):Summable (fun n=>‖shift c k n‖):=
  (summable_nat_add_iff k).mpr hc
lemma eval_shift {T:R} (hT:‖T‖≤1) {c:ℕ→ℂ} (hc:Summable (fun n=>‖c n‖)) (k:ℕ)
    (hz:∀ j<k,c j=0):evalSeq T c=T^k*evalSeq T (shift c k):=by
  unfold evalSeq
  have H:∑ i∈range k,c i • T^i=0:=sum_eq_zero (fun i hi=>by rw [hz i (mem_range.mp hi),zero_smul])
  have hs:=(eval_summable hT hc).sum_add_tsum_nat_add k
  rw [H,zero_add] at hs
  rw [←hs,←(eval_summable hT (shift_summable hc k)).tsum_mul_left (T^k)]
  apply tsum_congr; intro n
  unfold shift
  rw [mul_smul_comm,←pow_add,Nat.add_comm]
lemma eval_head {T:R} (hT:‖T‖≤1) {c:ℕ→ℂ} (hc:Summable (fun n=>‖c n‖)):
    evalSeq T c=c 0 • 1 + T*evalSeq T (shift c 1):=by
  unfold evalSeq
  have hs:=(eval_summable hT hc).sum_add_tsum_nat_add 1
  simp only [sum_range_one,pow_zero] at hs
  rw [←hs,←(eval_summable hT (shift_summable hc 1)).tsum_mul_left T]
  congr 1; apply tsum_congr; intro n; unfold shift
  rw [mul_smul_comm,pow_succ']
lemma eval_commute (T:R) (hT:‖T‖≤1) (c:ℕ→ℂ) (hc:Summable (fun n=>‖c n‖)):Commute T (evalSeq T c):=by
  unfold Commute SemiconjBy evalSeq
  rw [←(eval_summable hT hc).tsum_mul_left T,←(eval_summable hT hc).tsum_mul_right T]
  apply tsum_congr; intro n
  rw [mul_smul_comm,smul_mul_assoc]
  congr 1; exact (Commute.refl T).pow_right n

end Eval
end Barnes

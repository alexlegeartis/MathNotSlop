import Scope
import Gauss
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
namespace WQ
open Finset Polynomial
noncomputable section
def qnumP (n : ℕ) : Polynomial ℝ := ∑ i ∈ range n, X^i
def qfacP (n : ℕ) : Polynomial ℝ := ∏ i ∈ range n, qnumP (i+1)
def TP (n : ℕ) : Polynomial ℝ := ∏ i ∈ range n, (1+X^(i+1))
def evenP (n : ℕ) : Polynomial ℝ := ∏ i ∈ range n, qnumP (2*(i+1))
def oddP (n : ℕ) : Polynomial ℝ := ∏ i ∈ range n, qnumP (2*i+1)

lemma num_eval {q : ℝ} (hu : q<1) (n : ℕ) : eval q (qnumP n)=qnum q n := by
  rw [qnumP,eval_finsetSum]
  simp only [eval_pow,eval_X]
  rw [geom_sum_eq hu.ne,qnum,← neg_div_neg_eq]
  simp only [neg_sub]
lemma fac_eval {q : ℝ} (hu : q<1) (n : ℕ) : eval q (qfacP n)=qfac q n := by
  simp [qfacP,qfac,eval_prod,num_eval hu]
lemma T_eval (q : ℝ) (n : ℕ) : eval q (TP n)=T q n := by
  simp [TP,T,eval_prod,eval_pow,eval_X]
lemma even_eval {q : ℝ} (hu : q<1) (n : ℕ) : eval q (evenP n)=evenFac q n := by
  simp [evenP,evenFac,eval_prod,num_eval hu]
lemma odd_eval {q : ℝ} (hu : q<1) (n : ℕ) : eval q (oddP n)=oddFac q n := by
  simp [oddP,oddFac,eval_prod,num_eval hu]

def Wpoly (r t s k : ℕ) : Polynomial ℝ :=
  ∑ p ∈ literal r t s k, X^(uncancelled p + area p -(r+1).choose 2)
lemma Wpoly_eval (q : ℝ) (r t s k : ℕ) : eval q (Wpoly r t s k)=Wlit q r t s k := by
  simp [Wpoly,Wlit,eval_finsetSum,eval_pow,eval_X]

def rectDen (s a b c : ℕ) : Polynomial ℝ :=
  qfacP (s-c)*qfacP a*qfacP c*evenP b*TP (a+b)*TP (b+c)
def rectNum (s a b c : ℕ) : Polynomial ℝ :=
  X^((b+c)*(s-c)+c.choose 2) * qfacP s * qfacP (a+2*b+c)*TP (a+b+c)*TP b

lemma rectDen_nonzero (s a b c : ℕ) : rectDen s a b c ≠ 0 := by
  intro he
  have H := congrArg (eval (1/2 : ℝ)) he
  have hp := fp (q := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have ht := Tp (q := (1/2 : ℝ)) (by norm_num)
  have hpos : 0 < evenFac (1/2:ℝ) b := by rw [even_eq]; exact mul_pos (hp _) (ht _)
  simp only [rectDen,eval_mul,fac_eval (by norm_num : (1/2:ℝ)<1),
    even_eval (by norm_num : (1/2:ℝ)<1),T_eval,eval_zero] at H
  exact (ne_of_gt (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (hp _) (hp _)) (hp _)) hpos) (ht _)) (ht _))) H

lemma rect_polynomial (r t s k : ℕ) (hk : k≤r) (hs : k≤s) (ht : r-k≤t) :
    Wpoly r t s k * rectDen s (t-(r-k)) (r-k) k =
      rectNum s (t-(r-k)) (r-k) k := by
  apply eq_of_infinite_eval_eq
  refine (Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).mono ?_
  intro q hq
  have h0 := hq.1
  have h1 := hq.2
  simp only [Set.mem_ofPred_eq,eval_mul,Wpoly_eval,rectDen,rectNum,eval_pow,eval_X,
    fac_eval h1,even_eval h1,T_eval]
  rw [Wlit_closed h0 h1 r t s k hk hs ht]
  unfold P F
  have he (b : ℕ) : 0 < evenFac q b := by rw [even_eq]; exact mul_pos (fp h0 h1 _) (Tp h0 _)
  have f := fp h0 h1
  have tpos := Tp h0
  have hfs := (f (s-k)).ne'
  have hfa := (f (t-(r-k))).ne'
  have hfc := (f k).ne'
  have heb := (he (r-k)).ne'
  have hta := (tpos (t-(r-k)+(r-k))).ne'
  have htb := (tpos (r-k+k)).ne'
  field_simp [hfs,hfa,hfc,heb,hta,htb]
  <;> ring

def squareTerm (s n k : ℕ) : Polynomial ℝ :=
  X^(n*(s-k)+k.choose 2) * oddP n * gaussP s k * gaussP n k *
  ∏ i ∈ range k, (1+X^(n+i+1))

lemma square_polynomial (s n k : ℕ) : Wpoly n n s k = squareTerm s n k := by
  apply eq_of_infinite_eval_eq
  refine (Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).mono ?_
  intro q hq
  have h0 := hq.1
  have h1 := hq.2
  simp only [Set.mem_ofPred_eq,Wpoly_eval,squareTerm,eval_mul,eval_pow,eval_X,
    odd_eval h1,gaussP_eval h0 h1,eval_prod,eval_add,eval_one]
  by_cases hk : k≤n
  · by_cases hs : k≤s
    · simp only [hk,hs,if_true]
      rw [literal_square hk,W_square h0 h1 s n k hk hs]
    · rw [Wlit_zero q n n s k (by omega)]
      simp [hs]
  · rw [Wlit_zero q n n s k (by omega)]
    simp [hk]
end
end WQ

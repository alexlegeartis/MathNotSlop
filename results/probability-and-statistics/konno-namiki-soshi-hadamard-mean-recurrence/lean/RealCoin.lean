import Expectation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate BigOperators Matrix
namespace KNS

def realMat (M : Mat) : Prop := ∀ i j,(M i j).im=0

theorem real_zero : realMat (0:Mat) := by intro i j; simp

theorem real_one : realMat (1:Mat) := by intro i j; by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem real_add {M N : Mat} (hM : realMat M) (hN : realMat N) : realMat (M+N) := by
  intro i j; simp [hM i j,hN i j]

theorem real_mul {M N : Mat} (hM : realMat M) (hN : realMat N) : realMat (M*N) := by
  intro i j; rw [Matrix.mul_apply,Complex.im_sum]; exact sum_eq_zero fun k _=>by simp [Complex.mul_im,hM i k,hN k j]

theorem real_smul {M : Mat} {c : ℂ} (hc : c.im=0) (hM : realMat M) : realMat (c • M) := by
  intro i j; simp [Matrix.smul_apply,Complex.mul_im,hM i j,hc]

theorem real_adj {M : Mat} (hM : realMat M) : realMat Mᴴ := by intro i j; simp [Matrix.conjTranspose_apply,hM j i]

theorem real_sum {ι : Type*} (S : Finset ι) (M : ι→Mat) (h : ∀ i∈S,realMat (M i)) : realMat (∑ i∈S,M i) := by
  intro i j; simp only [Matrix.sum_apply,Complex.im_sum]; exact sum_eq_zero fun k hk=>h k hk i j

theorem real_P : realMat P := by intro i j; fin_cases i <;> fin_cases j <;> simp [P]
theorem real_Q : realMat Q := by intro i j; fin_cases i <;> fin_cases j <;> simp [Q]

theorem coeff_step (C : Coin) (n : ℕ) (x : ℤ) :
    coeff ((U C)^(n+1)) x=(P*C.C)*coeff ((U C)^n) (x+1)+(Q*C.C)*coeff ((U C)^n) (x-1) := by
  have H : (U C)^(n+1)=single (-1) (P*C.C)*(U C)^n+single 1 (Q*C.C)*(U C)^n := by
    calc (U C)^(n+1)=U C*(U C)^n := pow_succ' _ _
         _=(single (-1) (P*C.C)+single 1 (Q*C.C))*(U C)^n := congrArg (fun f : Laurent=>f*(U C)^n) (U_as_sum C)
         _=_ := add_mul _ _ _
  rw [H]
  change (single (-1) (P*C.C)*(U C)^n).coeff x+(single 1 (Q*C.C)*(U C)^n).coeff x=_
  rw [AddMonoidAlgebra.coeff_single_mul_apply,AddMonoidAlgebra.coeff_single_mul_apply]
  simp [sub_eq_add_neg,add_comm]

theorem coeff_real (C : Coin) (hC : realMat C.C) (n : ℕ) (x : ℤ) : realMat (coeff ((U C)^n) x) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,←single_one]
    by_cases h : x=0
    · subst x; rw [coeff_single_same]; exact real_one
    · rw [coeff_single_ne (Ne.symm h)]; exact real_zero
  | succ n ih =>
    rw [coeff_step]
    exact real_add (real_mul (real_mul real_P hC) (ih _)) (real_mul (real_mul real_Q hC) (ih _))

theorem mean_real (C : Coin) (hC : realMat C.C) (n : ℕ) : realMat (ct (K C n)) := by
  rw [K,ct_moment]
  exact real_sum _ _ (fun j _=>real_smul (by simp) (real_mul (real_adj (coeff_real C hC n j)) (coeff_real C hC n j)))

def realCoin (r s : ℝ) (h : r^2+s^2=1) : Coin where
  C := !![(r:ℂ),(s:ℂ);(s:ℂ),-(r:ℂ)]
  left := by
    have H : (r:ℂ)^2+(s:ℂ)^2=1 := by exact_mod_cast h
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.one_apply] <;> ring_nf at H ⊢ <;> exact H
  right := by
    have H : (r:ℂ)^2+(s:ℂ)^2=1 := by exact_mod_cast h
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.one_apply] <;> ring_nf at H ⊢ <;> exact H

theorem realCoin_real (r s : ℝ) (h : r^2+s^2=1) : realMat (realCoin r s h).C :=
  fun i j=>by fin_cases i <;> fin_cases j <;> simp [realCoin]

theorem V_realCoin (r s : ℝ) (h : r^2+s^2=1) :
    V (realCoin r s h)=((2*r^2-1:ℝ):ℂ) • Z+((2*r*s:ℝ):ℂ) • X := by
  have H : (r:ℂ)^2+(s:ℂ)^2=1 := by exact_mod_cast h
  have hS : (s:ℂ)^2=1-(r:ℂ)^2 := by rw [←H]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [V,realCoin,Z,X,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.smul_apply] <;>
    push_cast <;> ring_nf <;> rw [hS] <;> ring

def Xproj (C : Coin) (n : ℕ) : ℝ := (Matrix.trace (X*ct (K C n))).re/2

theorem tr_emb_mul (M : Mat) (L : Laurent) : tr (emb M*L)=Matrix.trace (M*ct L) := by
  rw [tr_eq,ct_eq,emb]
  change Matrix.trace ((AddMonoidAlgebra.single 0 M*L).coeff 0)=_
  rw [AddMonoidAlgebra.coeff_single_mul_apply]; simp

theorem real_decomp (C : Coin) (hC : realMat C.C) (n : ℕ) :
    ct (K C n)=((A C n:ℝ):ℂ) • Z+((Xproj C n:ℝ):ℂ) • X := by
  let M := ct (K C n)
  have hM : realMat M := mean_real C hC n
  have ht : Matrix.trace M=0 := by exact trace_K C n
  have hd : M 0 0+M 1 1=0 := by simpa [Matrix.trace,Fin.sum_univ_two] using ht
  have hs : M 0 1=M 1 0 := by
    have he := congrFun (congrFun (K_hermitian C n) 0) 1
    change star (M 1 0)=M 0 1 at he
    apply Complex.ext
    · have h := congrArg Complex.re he; simpa using h.symm
    · rw [hM 0 1,hM 1 0]
  have hz0 : (Z*M) 0 0=M 0 0 := by rw [Matrix.mul_apply,Fin.sum_univ_two]; simp [Z]
  have hz1 : (Z*M) 1 1= -(M 1 1) := by rw [Matrix.mul_apply,Fin.sum_univ_two]; simp [Z]
  have hx0 : (X*M) 0 0=M 1 0 := by rw [Matrix.mul_apply,Fin.sum_univ_two]; simp [X]
  have hx1 : (X*M) 1 1=M 0 1 := by rw [Matrix.mul_apply,Fin.sum_univ_two]; simp [X]
  have hdR : (M 0 0).re+(M 1 1).re=0 := by simpa using congrArg Complex.re hd
  have hA : (A C n:ℝ)=(M 0 0).re := by
    unfold A; rw [tr_emb_mul]; change (Matrix.trace (Z*M)).re/2=_
    rw [Matrix.trace,Fin.sum_univ_two]
    change ((Z*M) 0 0+(Z*M) 1 1).re/2=_
    rw [hz0,hz1,Complex.add_re,Complex.neg_re]
    linarith
  have hB : Xproj C n=(M 0 1).re := by
    unfold Xproj; change (Matrix.trace (X*M)).re/2=_
    rw [Matrix.trace,Fin.sum_univ_two]
    change ((X*M) 0 0+(X*M) 1 1).re/2=_
    rw [hx0,hx1,←hs,Complex.add_re]; ring
  change M=(_:_)
  rw [hA,hB]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Z,X,Matrix.smul_apply,hM 0 0,hM 0 1,hM 1 0,hM 1 1,←hs] <;> linarith

theorem projected_real_B (r s : ℝ) (h : r^2+s^2=1) (n : ℕ) :
    B (realCoin r s h) n=(2*r^2-1)*A (realCoin r s h) n+2*r*s*Xproj (realCoin r s h) n := by
  unfold B A Xproj
  rw [tr_emb_mul,tr_emb_mul,V_realCoin,add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul]
  simp only [smul_eq_mul,←Complex.ofReal_pow,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_mul,mul_zero,sub_zero]
  ring

theorem full_mean_matrix (r s : ℝ) (h : r^2+s^2=1) (hrs : r*s≠0) (n : ℕ) :
    ct (K (realCoin r s h) n)=((A (realCoin r s h) n:ℝ):ℂ) • Z+
      (((B (realCoin r s h) n-(2*r^2-1)*A (realCoin r s h) n)/(2*r*s):ℝ):ℂ) • X := by
  rw [real_decomp _ (realCoin_real r s h),projected_real_B]
  have he : (((2*r^2-1)*A (realCoin r s h) n+2*r*s*Xproj (realCoin r s h) n)-(2*r^2-1)*A (realCoin r s h) n)/(2*r*s)=Xproj (realCoin r s h) n := by
    apply (div_eq_iff (show 2*r*s≠0 by rw [mul_assoc]; exact mul_ne_zero (by norm_num) hrs)).2
    ring
  rw [he]

def hadamard : Coin := realCoin (1/Real.sqrt 2) (1/Real.sqrt 2) (by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hp := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)
  field_simp [hp.ne']; nlinarith)

theorem hadamard_V : V hadamard=X := by
  unfold hadamard
  rw [V_realCoin]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hp := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)
  have h1 : 2*(1/Real.sqrt 2)^2-1=0 := by field_simp [hp.ne']; nlinarith
  have h2 : 2*(1/Real.sqrt 2)*(1/Real.sqrt 2)=1 := by field_simp [hp.ne']; nlinarith
  rw [h1,h2]; simp

theorem hadamard_decomp (n : ℕ) : ct (K hadamard n)=((A hadamard n:ℝ):ℂ) • Z+((B hadamard n:ℝ):ℂ) • X := by
  rw [real_decomp hadamard (realCoin_real _ _ _),B,hadamard_V,tr_emb_mul]
  rfl

theorem hadamard_mean (n : ℕ) (φ : Vec) : mean hadamard n φ =
    -A hadamard n*(Complex.normSq (φ 0)-Complex.normSq (φ 1))-
    B hadamard n*((conj (φ 0)*φ 1+φ 0*conj (φ 1)).re) := by
  rw [mean_quad,hadamard_decomp,map_add,quad_smul,quad_smul]
  simp [quad,Z,X,dotProduct,Matrix.mulVec,Fin.sum_univ_two,Pi.star_apply,Complex.mul_re,Complex.add_re,Complex.neg_re,Complex.normSq]
  ring

end KNS

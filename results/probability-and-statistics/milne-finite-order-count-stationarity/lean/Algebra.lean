import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace MFC
open scoped BigOperators Matrix
open Matrix
noncomputable section

/-- Bool coordinates give the usual binary integer. -/
def encode {p : ℕ} (b : Fin p → Bool) : ℕ :=
  ∑ r, if b r then 2^r.val else 0

lemma encode_cons {p:ℕ} (b:Bool) (v:Fin p→Bool) :
    encode (Fin.cons b v) = (if b then 1 else 0) + 2 * encode v := by
  unfold encode
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all <;> ring

/-- Every integer below 2^p has a binary word of length p. -/
lemma encode_surj (p:ℕ) : ∀ n:ℕ, n<2^p → ∃ b:Fin p→Bool, encode b=n := by
  induction p with
  | zero =>
    intro n hn
    have : n=0 := by simpa using hn
    subst n
    exact ⟨fun i=>Fin.elim0 i,by simp [encode]⟩
  | succ p ih =>
    intro n hn
    rw [pow_succ] at hn
    have hlt:n/2<2^p:=by omega
    obtain ⟨b,hb⟩:=ih (n/2) hlt
    refine ⟨Fin.cons (decide (n%2=1)) b,?_⟩
    rw [encode_cons,hb]
    by_cases h:n%2=1 <;> simp [h] <;> omega

/-- Codes for rows indexed 0,...,k-1, all nonzero of length p+1. -/
def code (p:ℕ) (i:Fin (2^p)) : Fin (p+1)→Bool :=
  Classical.choose (encode_surj (p+1) (i.val+1) (by
    rw [pow_succ]
    have := i.isLt
    have : 0<2^p := by positivity
    omega))

lemma encode_code (p:ℕ) (i:Fin (2^p)) : encode (code p i)=i.val+1 :=
  by
    unfold code
    exact Classical.choose_spec (encode_surj (p+1) (i.val+1) (by
      rw [pow_succ]
      have hi := i.isLt
      have hp : 0<2^p := by positivity
      omega))

/-- Products of factors indexed by a binary word. -/
lemma prod_binary {q:ℕ} (b:Fin q→Bool) (x:ℝ) :
    (∏ r, if b r then x^(2^r.val) else 1)=x^encode b := by
  unfold encode
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro r _
  split <;> simp_all

/-- Square C has dependent columns if their sum is zero.
    Its product with any V then has zero determinant. -/
lemma det_comp_zero {k:ℕ} (hk:0<k) (C V:Matrix (Fin k) (Fin k) ℝ)
    (hC:∀ i,∑ j,C i j=0) : (C*V).det=0 := by
  have H:C.det=0:=by
    have hkern:C *ᵥ (fun _=>1)=0:=by
      ext i
      simpa [Matrix.mulVec,dotProduct] using hC i
    exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
      hkern (i:=⟨0,hk⟩) (one_mem _)
  rw [Matrix.det_mul,H,zero_mul]

/-- Difference-of-powers matrix is nonsingular when x_j are distinct and never 1.
    Apply the Vandermonde on the nodes 1,x_0,...,x_{k-1}. -/
lemma det_power_sub_one {k:ℕ} (x:Fin k→ℝ) (hx:Function.Injective x) (h1:∀ j,x j≠1) :
    (Matrix.of (fun i j:Fin k=>x j^(i.val+1)-1)).det≠0 := by
  let A:Matrix (Fin k) (Fin k) ℝ:=Matrix.of (fun i j=>x j^(i.val+1)-1)
  change A.det≠0
  intro hD
  have hDT:Aᵀ.det=0:=by rwa [Matrix.det_transpose]
  obtain ⟨v,hv,hker⟩:=(Matrix.exists_mulVec_eq_zero_iff).mpr hDT
  let w:Fin (k+1)→ℝ:=Fin.cons (-(∑ i,v i)) v
  let y:Fin (k+1)→ℝ:=Fin.cons 1 x
  have hy:Function.Injective y:=by
    intro a
    refine Fin.cases ?_ (fun a'=>?_) a
    · intro b
      refine Fin.cases ?_ (fun b'=>?_) b
      · intro _; rfl
      · intro hab
        exact False.elim (h1 b' (by simpa [y] using hab.symm))
    · intro b
      refine Fin.cases ?_ (fun b'=>?_) b
      · intro hab
        exact False.elim (h1 a' (by simpa [y] using hab))
      · intro hab
        exact congrArg Fin.succ (hx (by simpa [y] using hab))
  have hkerv:Matrix.vandermonde y *ᵥ w=0:=by
    ext j
    refine Fin.cases ?_ (fun j'=>?_) j
    · simp [Matrix.mulVec,dotProduct,w,y,Fin.sum_univ_succ]
    · have h:=congrFun hker j'
      simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply, A, Matrix.of_apply,
        Pi.zero_apply] at h
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      simp only [Matrix.vandermonde_apply, Fin.val_zero, pow_zero, one_mul,
        Fin.val_succ, w, Fin.cons_zero, Fin.cons_succ, y, Pi.zero_apply]
      simp_rw [sub_mul,one_mul] at h
      rw [Finset.sum_sub_distrib] at h
      linarith
  have hw:=Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hy) hkerv
  apply hv
  funext i
  simpa [w] using congrFun hw i.succ

end
end MFC


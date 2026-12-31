import Oracle
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Bounds
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset Polynomial Classical
open scoped BigOperators
namespace CMP

lemma fits_nat_bound (v b:ℕ) (h:v ≤ 2^b) : Fits (v:ℚ) b := by
  have hh:|(v:ℤ)| ≤ (2:ℤ)^b:=by exact_mod_cast h
  exact_mod_cast fits_int hh

def uBits (m n B:ℕ) : ℕ := m*(n*(dBits n B+1)+1)+1
def rhoBits (m n B:ℕ) : ℕ := uBits m n B+2

lemma fits_Uq {m k B:ℕ} {x:QV (m+k)} (h:∀ i,Fits (x i) B) :
    Fits (Uq x) (uBits m (m+k) B) := by
  unfold Uq uBits
  have hin : ∀ i:Fin m, Fits (∑ j:Fin (m+k), |D x i j|) ((m+k)*(dBits (m+k) B+1)) := by
    intro i
    simpa using fits_sum (Finset.univ:Finset (Fin (m+k))) (fun j=>|D x i j|)
      (dBits (m+k) B) (fun j _=>(fits_D h i j).abs)
  have hs:Fits (∑ i:Fin m,∑ j:Fin (m+k),|D x i j|) (m*((m+k)*(dBits (m+k) B+1)+1)):=by
    simpa using fits_sum (Finset.univ:Finset (Fin m)) (fun i=>∑ j:Fin (m+k),|D x i j|)
      ((m+k)*(dBits (m+k) B+1)) (fun i _=>hin i)
  simpa using fits_one.add hs

lemma fits_rhoq {m k B:ℕ} {x:QV (m+k)} (h:∀ i,Fits (x i) B) :
    Fits (rhoq x) (rhoBits m (m+k) B) := by
  unfold rhoq rhoBits
  have h4:Fits 4 2 := by exact fits_nat_bound 4 2 (by norm_num)
  have hh:=fits_one.div (h4.mul (fits_Uq h))
  convert hh using 1 <;> omega

lemma fits_centerq {m k B:ℕ} {x:QV (m+k)} (h:∀ i,Fits (x i) B) (i:Fin m):
    Fits (centerq x i) (rhoBits m (m+k) B+1) := by
  unfold centerq
  have h2:Fits 2 1:=by exact fits_nat_bound 2 1 (by norm_num)
  convert h2.mul (fits_rhoq h) using 1 <;> omega

lemma fits_invMax {m k L:ℕ} {x:QV (m+k)} (h:∀ i j,Fits (invT x i j) L) :
    Fits (invMax x) L := by
  unfold invMax
  have hmem:=Finset.max'_mem (insert 0 ((Finset.univ:Finset (Fin m×Fin m)).image (fun p=>|invT x p.1 p.2|))) (by simp)
  rcases Finset.mem_insert.mp hmem with hz|hz
  · rw [hz]; exact fits_zero.mono (Nat.zero_le _)
  · obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hz
    rw [←he]
    exact (h p.1 p.2).abs

lemma fits_Rq {m k L:ℕ} {x:QV (m+k)} (h:∀ i j,Fits (invT x i j) L) :
    Fits (Rq x) (m+L+1) := by
  unfold Rq
  convert (fits_nat m).mul (fits_one.add (fits_invMax h)) using 1 <;> omega

lemma fits_qmv {m n B C:ℕ} (A:Fin m→Fin n→ℚ) (v:QV n)
    (hA:∀ i j,Fits (A i j) B) (hv:∀ j,Fits (v j) C) (i:Fin m) :
    Fits (qmv A v i) (n*(B+C+1)) :=
  fits_qdot (A i) v (hA i) hv

lemma fits_qtv {m n B C:ℕ} (A:Fin m→Fin n→ℚ) (a:QV m)
    (hA:∀ i j,Fits (A i j) B) (ha:∀ i,Fits (a i) C) (j:Fin n) :
    Fits (qtv A a j) (m*(B+C+1)) :=
  fits_qdot (fun i=>A i j) a (fun i=>hA i j) ha

lemma fits_qsgn (v:ℚ) : Fits (qsgn v) 0 := by
  unfold qsgn
  split
  · simpa using fits_one.neg
  · split
    · exact fits_one
    · exact fits_zero

lemma fits_sign_separator {m k B:ℕ} {x:QV (m+k)} (hx:∀ j,Fits (x j) B)
    (a:QV m) (i:Fin m) :
    Fits (qmv (D x) (signVec x a) i) ((m+k)*(dBits (m+k) B+1)) := by
  simpa using fits_qmv (D x) (signVec x a) (fits_D hx) (fun j=>fits_qsgn _) i

lemma fits_max_sub {v t:ℚ} {B C:ℕ} (h:Fits v B) (ht:Fits t C) : Fits (max (v-t) 0) (B+C+1) := by
  rcases le_total 0 (v-t) with h0|h0
  · rw [max_eq_left h0]; exact h.sub ht
  · rw [max_eq_right h0]; exact fits_zero.mono (Nat.zero_le _)

lemma fits_qspline {m k B C:ℕ} {x:QV (m+k)} (hx:∀ j,Fits (x j) B)
    {t:ℚ} (ht:Fits t C) (i:Fin m) :
    Fits (qspline x t i) ((m+k)*(dBits (m+k) B+(k-1)*(B+C+1)+1)) := by
  exact fits_qmv (D x) _ (fits_D hx) (fun j=>(fits_max_sub (hx j) ht).pow _) i

lemma fits_trunc_coeff {n p B:ℕ} {x:QV n} (hx:∀ j,Fits (x j) B)
    (l:Fin (n-1)) (j:Fin n) (r:ℕ) :
    Fits ((truncPoly p x l j).coeff r) (p*B+p) := by
  unfold truncPoly
  split
  · have he: (Polynomial.C (x j)-Polynomial.X:ℚ[X])=Polynomial.C (-1)*(Polynomial.X+Polynomial.C (-(x j))) := by
      simp [sub_eq_add_neg,neg_add,add_comm]
    rw [he,mul_pow,←Polynomial.C_pow,Polynomial.coeff_C_mul,Polynomial.coeff_X_add_C_pow]
    have hs:Fits (-1:ℚ) 0:=by simpa using fits_one.neg
    have hc:=fits_nat_bound (p.choose r) p (Nat.choose_le_two_pow p r)
    have hp: Fits ((-x j)^(p-r)) (p*B) :=
      ((hx j).neg.pow (p-r)).mono (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    simpa [mul_assoc] using (hs.pow p).mul (hp.mul hc)
  · simp only [coeff_zero]; exact fits_zero.mono (Nat.zero_le _)

def pieceBits (m k B C:ℕ) : ℕ :=
  m*((m+k)*(C+dBits (m+k) B+((k-1)*B+(k-1))+1)+1)

lemma fits_piece_coeff {m k B C:ℕ} {x:QV (m+k)} (hx:∀ j,Fits (x j) B) {a:QV m}
    (ha:∀ i,Fits (a i) C) (l:Fin (m+k-1)) (r:ℕ) :
    Fits ((piece x a l).coeff r) (pieceBits m k B C) := by
  unfold piece pieceBits
  rw [Polynomial.finsetSum_coeff]
  have hi:∀ i:Fin m,Fits ((∑ j:Fin (m+k), Polynomial.C (a i*D x i j)*truncPoly (k-1) x l j).coeff r)
      ((m+k)*(C+dBits (m+k) B+((k-1)*B+(k-1))+1)) := by
    intro i
    rw [Polynomial.finsetSum_coeff]
    have hterm:∀ j:Fin (m+k),Fits ((Polynomial.C (a i*D x i j)*truncPoly (k-1) x l j).coeff r)
        (C+dBits (m+k) B+((k-1)*B+(k-1))) := by
      intro j
      rw [Polynomial.coeff_C_mul]
      exact ((ha i).mul (fits_D hx i j)).mul (fits_trunc_coeff hx l j r)
    simpa using fits_sum (Finset.univ:Finset (Fin (m+k))) _ _ (fun j _=>hterm j)
  simpa using fits_sum (Finset.univ:Finset (Fin m)) _ _ (fun i _=>hi i)

#print axioms fits_piece_coeff
#print axioms fits_qspline
#print axioms fits_rhoq
end CMP

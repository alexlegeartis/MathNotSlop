import Walk
import Mathlib.Data.Complex.BigOperators

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate BigOperators Matrix
namespace KNS

@[simp] theorem adj_coeff (f : Laurent) (i : ℤ) : coeff (adj f) i=(coeff f (-i))ᴴ := by
  induction f using laurent_induction with
  | hz => simp [coeff]
  | ha a b ha hb => simp [coeff,ha,hb,Matrix.conjTranspose_add]
  | hs j C =>
    rw [adj_single]
    by_cases h : j = -i
    · subst j; simp
    · have h' : -j≠i := by intro he; apply h; omega
      rw [coeff_single_ne h,coeff_single_ne h']; simp

theorem deriv_sum (f : Laurent) : deriv f=∑ j∈f.coeff.support,single j ((-(j:ℂ)) • f.coeff j) := by
  rfl

theorem as_sum (f : Laurent) : f=∑ j∈f.coeff.support,single j (f.coeff j) :=
  (AddMonoidAlgebra.sum_coeff_single f).symm

theorem ct_product (f g : Laurent) : ct (adj f*g)=∑ j∈g.coeff.support,(coeff f j)ᴴ*coeff g j := by
  conv_lhs => rw [as_sum g]
  rw [mul_sum,map_sum]
  apply sum_congr rfl
  intro j hj
  rw [ct_eq]
  change (adj f * AddMonoidAlgebra.single j (g.coeff j)).coeff 0=_
  rw [AddMonoidAlgebra.coeff_mul_single_apply,zero_add]
  change coeff (adj f) (-j)*_=_
  rw [adj_coeff,neg_neg]

theorem ct_moment (f : Laurent) : ct (adj f*deriv f)=
    ∑ j∈f.coeff.support,(-(j:ℂ)) • ((coeff f j)ᴴ*coeff f j) := by
  rw [deriv_sum,mul_sum,map_sum]
  apply sum_congr rfl
  intro j hj
  rw [ct_eq]
  change (adj f * AddMonoidAlgebra.single j (-(j:ℂ) • f.coeff j)).coeff 0=_
  rw [AddMonoidAlgebra.coeff_mul_single_apply,zero_add]
  change coeff (adj f) (-j)*_=_
  rw [adj_coeff,neg_neg,Matrix.mul_smul]

theorem ct_adj (f : Laurent) : ct (adj f)=(ct f)ᴴ := by rw [ct_eq,adj_coeff,neg_zero,←ct_eq]

theorem K_hermitian (C : Coin) (n : ℕ) : (ct (K C n))ᴴ=ct (K C n) := by
  rw [K,ct_moment,Matrix.conjTranspose_sum]
  apply sum_congr rfl
  intro j hj
  simp [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul]

abbrev Vec := Fin 2→ℂ

def amplitude (C : Coin) (n : ℕ) (x : ℤ) (φ : Vec) : Vec := (coeff ((U C)^n) x) *ᵥ φ

theorem U_as_sum (C : Coin) : U C=single (-1) (P*C.C)+single 1 (Q*C.C) := by
  simp [U,shift,emb,add_mul]

theorem amplitude_initial (C : Coin) (φ : Vec) (x : ℤ) : amplitude C 0 x φ=if x=0 then φ else 0 := by
  unfold amplitude
  rw [pow_zero,←single_one]
  by_cases hx : x=0
  · subst x; simp
  · rw [coeff_single_ne (Ne.symm hx)]; simp [hx]

theorem amplitude_step (C : Coin) (n : ℕ) (x : ℤ) (φ : Vec) :
    amplitude C (n+1) x φ = (P*C.C) *ᵥ amplitude C n (x+1) φ + (Q*C.C) *ᵥ amplitude C n (x-1) φ := by
  unfold amplitude
  have H : (U C)^(n+1)=single (-1) (P*C.C)*(U C)^n+single 1 (Q*C.C)*(U C)^n := by
    calc (U C)^(n+1)=U C*(U C)^n := pow_succ' _ _
         _=(single (-1) (P*C.C)+single 1 (Q*C.C))*(U C)^n := congrArg (fun f : Laurent=>f*(U C)^n) (U_as_sum C)
         _=_ := add_mul _ _ _
  rw [H]
  change ((single (-1) (P*C.C)*(U C)^n).coeff x+(single 1 (Q*C.C)*(U C)^n).coeff x) *ᵥ φ = _
  rw [AddMonoidAlgebra.coeff_single_mul_apply,AddMonoidAlgebra.coeff_single_mul_apply,add_mulVec]
  simp only [neg_neg,sub_eq_add_neg,add_comm 1 x,add_comm (-1) x,Matrix.mulVec_mulVec]

-- All sums over the finite coefficient support; outside it amplitudes vanish.
def prob (C : Coin) (n : ℕ) (x : ℤ) (φ : Vec) : ℝ := ∑ i,Complex.normSq (amplitude C n x φ i)
def mean (C : Coin) (n : ℕ) (φ : Vec) : ℝ :=
  ∑ x∈((U C)^n).coeff.support,(x:ℝ)*prob C n x φ

def quad (φ : Vec) : Mat→+ℂ where
  toFun := fun M=>dotProduct (star φ) (M *ᵥ φ)
  map_zero' := by simp
  map_add' A B := by rw [add_mulVec,dotProduct_add]

theorem quad_smul (φ : Vec) (r : ℂ) (M : Mat) : quad φ (r • M)=r*quad φ M := by
  change dotProduct (star φ) ((r • M)*ᵥ φ)=_
  rw [smul_mulVec,dotProduct_smul]
  rfl

theorem quad_gram (φ : Vec) (M : Mat) : quad φ (Mᴴ*M)=(∑ i,Complex.normSq ((M*ᵥφ) i) : ℝ) := by
  change dotProduct (star φ) ((Mᴴ*M)*ᵥφ)=_
  rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose]
  rw [show (star (star φ) : Vec)=φ from funext (fun i=>star_star (φ i))]
  -- Explicit link from the Hilbert quadratic form to the Born probability.
  simp only [dotProduct,Pi.star_apply,Complex.normSq_eq_conj_mul_self,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i hi
  rfl

theorem normalization (C : Coin) (n : ℕ) (φ : Vec) (hφ : ∑ i,Complex.normSq (φ i)=1) :
    ∑ x∈((U C)^n).coeff.support,prob C n x φ=1 := by
  have h := congrArg (quad φ) (ct_product ((U C)^n) ((U C)^n))
  rw [left_power,ct_eq,←single_one,coeff_single_same,map_sum] at h
  have hr : (quad φ (1:Mat)).re=1 := by
    have H := quad_gram φ (1:Mat)
    simp [hφ] at H
    rw [H]; norm_num
  have he := congrArg Complex.re h
  rw [hr] at he
  simp only [Complex.re_sum,quad_gram,Complex.ofReal_re,prob,amplitude] at he
  exact he.symm

theorem mean_quad (C : Coin) (n : ℕ) (φ : Vec) : mean C n φ=-(quad φ (ct (K C n))).re := by
  rw [K,ct_moment,map_sum]
  simp only [Complex.re_sum,quad_smul,quad_gram,Complex.ofReal_sum,Complex.neg_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [←Finset.sum_neg_distrib]
  unfold mean prob amplitude
  apply sum_congr rfl
  intro x hx
  ring

end KNS

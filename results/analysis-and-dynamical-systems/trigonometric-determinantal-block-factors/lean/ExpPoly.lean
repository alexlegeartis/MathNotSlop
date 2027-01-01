module
public import Trig
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section
open scoped Matrix ComplexConjugate BigOperators
open Matrix Polynomial Finset
namespace TDBF
noncomputable def freqSet (k : ℕ) : Finset ℤ :=
  (range (2+k+1)).biUnion fun d=>((signal k).coeff d).coeff.support
noncomputable def freqPoly (k : ℕ) (e : ℤ) : ℂ[X] :=
  ∑ d∈range (2+k+1), C (((signal k).coeff d).coeff e)*X^d

theorem freqPoly_coeff (k d : ℕ) (e : ℤ) (hd : d<2+k+1) :
    (freqPoly k e).coeff d=((signal k).coeff d).coeff e := by
  unfold freqPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single d]
  · simp
  · intro j hj hne
    simp [hne.symm]
  · simp [hd]

theorem freq_two_mem (k : ℕ) : (2:ℤ)∈freqSet k := by
  unfold freqSet
  exact mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),Finsupp.mem_support_iff.mpr (signal_nonzero_frequency k)⟩
theorem freq_two_ne_zero (k : ℕ) : freqPoly k 2≠0 := by
  intro h
  have hh := freqPoly_coeff k k 2 (by omega)
  rw [h,coeff_zero] at hh
  exact signal_nonzero_frequency k hh.symm

theorem evalL_expand (x : ℂ) (hx : x≠0) (f : LC) (S : Finset ℤ)
    (hs : f.coeff.support⊆S) :
    evalL x hx f=∑ e∈S,f.coeff e*x^e := by
  have hh := congrArg (evalL x hx) (AddMonoidAlgebra.sum_coeff_single f)
  rw [Finsupp.sum,map_sum] at hh
  simp only [evalL_single] at hh
  rw [←hh]
  apply Finset.sum_subset hs
  intro e he he'
  have h0 := Finsupp.notMem_support_iff.mp he'
  simp [h0]

theorem evalSignal_expansion (k t n : ℕ) :
    evalSignal k t n =
    ∑ e∈freqSet k,(freqPoly k e).eval ((2+k+t*n:ℕ):ℂ) * ((w^t)^e)^n := by
  unfold evalSignal
  have hd : (signal k).natDegree<2+k+1 := by rw [signal_degree]; omega
  rw [eval₂_eq_sum_range' _ hd]
  have hsub (d : ℕ) (hd' : d∈range (2+k+1)) :
      ((signal k).coeff d).coeff.support⊆freqSet k := by
    intro e he
    exact mem_biUnion.mpr ⟨d,hd',he⟩
  have hh : ∀ d∈range (2+k+1),
     evalL ((w^t)^n) (pow_ne_zero _ (pow_ne_zero _ w_nonzero)) ((signal k).coeff d) *
      ((2+k+t*n:ℕ):ℂ)^d =
      ∑ e∈freqSet k, (((signal k).coeff d).coeff e * ((w^t)^e)^n) * ((2+k+t*n:ℕ):ℂ)^d := by
    intro d hd'
    rw [evalL_expand _ _ _ _ (hsub d hd'),sum_mul]
    simp_rw [power_zpow_comm (w^t) (pow_ne_zero _ w_nonzero)]
  rw [Finset.sum_congr rfl hh,sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  unfold freqPoly
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X_pow]
  rw [sum_mul]
  apply Finset.sum_congr rfl
  intro d hd'
  ring

noncomputable def base (k t : ℕ) : ℂ := (((4:ℂ)^(2+k))⁻¹)^t
noncomputable def α (k t : ℕ) (e : ℤ) : ℂ := base k t * (w^t)^e
noncomputable def denom (k : ℕ) : ℂ := conj ((VandTop (rFin k)).det)*(VandTop (rFin k)).det
theorem denom_ne (k : ℕ) : denom k≠0 :=
  mul_ne_zero (by simpa using vandtop_det_ne_zero (rFin k) (rFin_inj k)) (vandtop_det_ne_zero _ (rFin_inj k))

noncomputable def affine (k t : ℕ) : ℂ[X] := C ((2+k:ℕ):ℂ)+C (t:ℂ)*X
noncomputable def runPoly (k t : ℕ) (e : ℤ) : ℂ[X] := C ((denom k)⁻¹) * (freqPoly k e).comp (affine k t)
theorem affine_eval (k t n : ℕ) : (affine k t).eval (n:ℂ) = ((2+k+t*n:ℕ):ℂ) := by
  simp [affine]

theorem runPoly_two_ne (k t : ℕ) (ht : 0<t) : runPoly k t 2≠0 := by
  unfold runPoly
  apply mul_ne_zero (C_ne_zero.mpr (inv_ne_zero (denom_ne k)))
  intro h
  have hnd : (affine k t).natDegree≠0 := by
    intro he
    have hh := coeff_eq_zero_of_natDegree_lt (p:=affine k t) (n:=1) (by omega)
    simp [affine] at hh
    omega
  have hcomp := (comp_eq_zero_iff.mp h)
  rcases hcomp with h0|⟨_,h0⟩
  · exact freq_two_ne_zero k h0
  · apply hnd; rw [h0,natDegree_C]

theorem base_ne (k t : ℕ) : base k t≠0 := pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ (by norm_num)))
theorem α_norm (k t : ℕ) (e : ℤ) : ‖α k t e‖=‖base k t‖ := by
  simp [α,norm_mul,norm_zpow,norm_pow,w_norm]

theorem w_zpow_eq_one {e : ℤ} (he : e≠0) : w^e≠1 := by
  intro h
  cases e with
  | ofNat a =>
    have ha : a≠0 := by intro hz; subst a; exact he rfl
    exact w_infinite_order a (Nat.pos_of_ne_zero ha) (by simpa using h)
  | negSucc a =>
    have hz : Int.negSucc a= -((a+1:ℕ):ℤ) := by omega
    rw [hz,zpow_neg,zpow_natCast] at h
    have hh : (w^(a+1))⁻¹=1 := h
    exact w_infinite_order (a+1) (by omega) (by simpa using inv_eq_one.mp hh)

theorem α_inj (k t : ℕ) (ht : 0<t) : Function.Injective (α k t) := by
  intro e f he
  have h := mul_left_cancel₀ (base_ne k t) he
  have hpow : w^((t:ℤ)*(e-f))=1 := by
    rw [zpow_mul,zpow_natCast,zpow_sub₀ (pow_ne_zero _ w_nonzero),h]
    exact div_self (zpow_ne_zero _ (pow_ne_zero _ w_nonzero))
  by_contra hn
  exact w_zpow_eq_one (mul_ne_zero (by omega) (sub_ne_zero.mpr hn)) hpow

theorem α_two_nonperiodic (t n : ℕ) (ht : 0<t) (hn : 0<n) :
    (((w^t)^(2:ℤ))^n)≠1 := by
  norm_cast
  rw [←pow_mul,←pow_mul]
  exact w_infinite_order _ (Nat.mul_pos ht (Nat.mul_pos (by decide : 0<2) hn))

theorem run_exponential_polynomial (k t n : ℕ) (ht : k=0 ∨ k∣t) :
    run k (t*n)=∑ e∈freqSet k,(runPoly k t e).eval (n:ℂ) * α k t e ^ n := by
  rw [run_signal k t n ht,evalSignal_expansion,mul_sum,div_eq_mul_inv,sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  unfold runPoly α base denom
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,affine_eval,mul_pow]
  ring

#print axioms TDBF.run_exponential_polynomial
#print axioms TDBF.runPoly_two_ne
#print axioms TDBF.α_two_nonperiodic
end TDBF

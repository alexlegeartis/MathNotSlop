module
public import Evaluation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section
open scoped Matrix ComplexConjugate BigOperators
open Matrix Polynomial Finset
namespace TDBF
noncomputable def corr (q : ℂ[X]) (m : ℕ) (d : ℤ) : ℂ :=
  ∑ a∈range (m+1),∑ b∈range (m+1),
    if (a:ℤ)-(b:ℤ)=d then q.coeff a * conj (q.coeff b) else 0

theorem shift_coeff_sum (q : ℂ[X]) (m i t : ℕ) (hdeg : q.natDegree≤m) :
    (X^i*q).coeff t = ∑ a∈range (m+1), if i+a=t then q.coeff a else 0 := by
  rw [coeff_X_pow_mul']
  by_cases hi : i≤t
  · rw [if_pos hi]
    rw [Finset.sum_eq_single (t-i)]
    · simp [Nat.add_sub_of_le hi]
    · intro a ha hn
      simp [show i+a≠t by omega]
    · intro hn
      have hh : m<t-i := by
        simp only [mem_range,not_lt] at hn
        omega
      simp [Nat.add_sub_of_le hi,coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hh)]
  · rw [if_neg hi]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    simp [show i+a≠t by omega]

theorem coeffGram_entry (q : ℂ[X]) (m n : ℕ) (hd : q.natDegree≤m) (i j : Fin n) :
    (coeffMat q m n*(coeffMat q m n)ᴴ) i j =
      corr q m ((j.val:ℤ)-(i.val:ℤ)) := by
  unfold coeffMat
  rw [catCols_star,cat_mul]
  change (∑ t:Fin m, (X^i.val*q).coeff t.val * conj ((X^j.val*q).coeff t.val))+
    (∑ t:Fin n, (X^i.val*q).coeff (m+t.val) *
      conj ((X^j.val*q).coeff (m+t.val)))=_
  let f : ℕ→ℂ := fun t=>(X^i.val*q).coeff t*conj ((X^j.val*q).coeff t)
  change (∑ t:Fin m, f t.val)+(∑ t:Fin n,f (m+t.val))=_
  rw [Fin.sum_univ_eq_sum_range (n:=m) f,
    Fin.sum_univ_eq_sum_range (n:=n) (fun t=>f (m+t)),←sum_range_add]
  change (∑ t∈range (m+n),(X^i.val*q).coeff t*conj ((X^j.val*q).coeff t))=_

  have hterm (t : ℕ) :
      (X^i.val*q).coeff t*conj ((X^j.val*q).coeff t)=
      ∑ a∈range (m+1),∑ b∈range (m+1),
       if i.val+a=t ∧ j.val+b=t then q.coeff a * conj (q.coeff b) else 0 := by
    rw [shift_coeff_sum q m _ _ hd,shift_coeff_sum q m _ _ hd,map_sum,sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h1 : i.val+a=t <;> by_cases h2 : j.val+b=t <;> simp [h1,h2]
  simp_rw [hterm]
  rw [sum_comm]
  unfold corr
  apply Finset.sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases he : (a:ℤ)-(b:ℤ)=(j.val:ℤ)-(i.val:ℤ)
  · have hh : i.val+a=j.val+b := by omega
    rw [if_pos he,Finset.sum_eq_single (i.val+a)]
    · simp [hh]
    · intro t ht hne
      simp [show i.val+a≠t from fun h=>hne h.symm]
    · intro hnot
      have hi := i.isLt
      have ha' := mem_range.mp ha
      exact False.elim (hnot (mem_range.mpr (by omega)))
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro t ht
    have hh : ¬(i.val+a=t ∧ j.val+b=t) := by
      intro h; exact he (by omega)
    simp [hh]

theorem corr_band (q : ℂ[X]) (m : ℕ) (d : ℤ)
    (hd : (m:ℤ)<d ∨ d < -(m:ℤ)) :
    corr q m d=0 := by
  unfold corr
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  rw [if_neg]
  intro hh
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  omega

noncomputable def kernel (k : ℕ) (i j : ℤ) : ℂ :=
  ((4:ℂ)^(2+k))⁻¹ * corr (p k) (2+k) (j-i)
noncomputable def run (k n : ℕ) : ℂ :=
  (Matrix.of (fun i j : Fin n=>kernel k i.val j.val)).det

theorem run_gram (k n : ℕ) :
    run k n=((4:ℂ)^(2+k))⁻¹ ^ n *
      (gram (rFin k) n).det / (conj ((VandTop (rFin k)).det)*(VandTop (rFin k)).det) := by
  have hmat : (Matrix.of (fun i j : Fin n=>kernel k i.val j.val)) =
    (((4:ℂ)^(2+k))⁻¹:ℂ) • (coeffMat (p k) (2+k) n*(coeffMat (p k) (2+k) n)ᴴ) := by
    ext i j
    rw [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,coeffGram_entry _ _ _ (by rw [p_deg])]
    rfl
  unfold run
  rw [hmat,Matrix.det_smul,Fintype.card_fin,
    coeff_determinant _ (p_monic k) (p_deg k) _ (rFin_inj k) (rFin_eval k)]
  ring

theorem run_signal (k t n : ℕ) (ht : k=0 ∨ k∣t) :
    run k (t*n)=((((4:ℂ)^(2+k))⁻¹)^t)^n *
      evalSignal k t n/(conj ((VandTop (rFin k)).det)*(VandTop (rFin k)).det) := by
  rw [run_gram,pow_mul,eval_signal k t n ht]

#print axioms TDBF.coeffGram_entry
#print axioms TDBF.run_signal
end TDBF

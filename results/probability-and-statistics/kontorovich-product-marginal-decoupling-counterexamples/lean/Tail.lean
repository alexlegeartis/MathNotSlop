import MixNorm
import Mathlib.Analysis.Complex.Exponential
open scoped BigOperators
open Set Function
namespace Kontorovich
noncomputable section

/-- Two explicit Chernoff inequalities. They follow from seven-term Taylor
bounds for the ordinary real exponential, rather than a probabilistic axiom. -/
theorem chernoff_fair : (1:ℝ)/2+(1/2)*Real.exp (1/2) ≤ Real.exp (9/32) := by
  have P := abs_le.mp (Real.exp_bound (x:=(1:ℝ)/2) (n:=7) (by norm_num) (by norm_num))
  have Q := abs_le.mp (Real.exp_bound (x:=(9:ℝ)/32) (n:=7) (by norm_num) (by norm_num))
  norm_num [Finset.sum_range_succ, Nat.factorial] at P Q
  linarith [P.2,Q.1]

theorem chernoff_bias : (1:ℝ)/4+(3/4)*Real.exp (-1/2) ≤ Real.exp (-11/32) := by
  have P := abs_le.mp (Real.exp_bound (x:=(-1:ℝ)/2) (n:=7) (by norm_num) (by norm_num))
  have Q := abs_le.mp (Real.exp_bound (x:=(-11:ℝ)/32) (n:=7) (by norm_num) (by norm_num))
  norm_num [Finset.sum_range_succ, Nat.factorial] at P Q
  linarith [P.2,Q.1]

theorem pair_mgf (p t : ℝ) :
    expect (pairWeight p) (fun s=>Real.exp (t*agree s))=(1-p)+p*Real.exp t := by
  rw [expect,Fintype.sum_prod_type]
  simp [pairWeight,agree]
  ring

theorem score_mgf (m : ℕ) (p t : ℝ) :
    expect (law m p) (fun x=>Real.exp (t*score x))=((1-p)+p*Real.exp t)^m := by
  have H (x : BlockWord m) : Real.exp (t*score x)=∏i,Real.exp (t*agree (x i)) := by
    rw [score,Finset.mul_sum,Real.exp_sum]
  simp_rw [H]
  rw [law,expect_product (fun _ : Fin m=>pairWeight p) (fun _ : Fin m=>fun s=>Real.exp (t*agree s))]
  simp [pair_mgf]

theorem mass_markov {X : Type*} [Fintype X] {w : Weight X} (hw : Valid w)
    (A : Set X) (f : X→ℝ) (k : ℝ) (hf : ∀x,0≤f x) (h : ∀x∈A,k≤f x) :
    mass w A*k ≤ expect w f := by
  classical
  unfold mass expect
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hxA : x∈A
  · simpa [hxA] using mul_le_mul_of_nonneg_left (h x hxA) (hw.1 x)
  · simp [hxA,mul_nonneg (hw.1 x) (hf x)]

theorem expect_indicator_const {X : Type*} [Fintype X] (w : Weight X) (A : Set X) (c : ℝ) :
    expect w (A.indicator (fun _=>c))=c*mass w A := by
  classical
  unfold mass expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : x∈A <;> simp [h,mul_comm]

theorem nu_tail (m : ℕ) :
    mass (nu m) (event m) ≤ Real.exp (-(m:ℝ)/32) := by
  have H := mass_markov (nu_full m).1 (event m) (fun x=>Real.exp ((1/2)*score x))
    (Real.exp (5*(m:ℝ)/16)) (fun _=> (Real.exp_pos _).le) (by
      intro x hx
      apply Real.exp_le_exp.mpr
      change 5*(m:ℝ)/8≤score x at hx
      linarith)
  rw [score_mgf] at H
  have P : ((1-(1:ℝ)/2)+(1/2)*Real.exp (1/2))^m≤Real.exp (9*(m:ℝ)/32) := by
    rw [show 9*(m:ℝ)/32=(m:ℝ)*(9/32) by ring,Real.exp_nat_mul]
    apply pow_le_pow_left₀
    · positivity
    · linarith [chernoff_fair]
  have K := (le_div_iff₀ (Real.exp_pos (5*(m:ℝ)/16))).2 (H.trans P)
  rw [←Real.exp_sub] at K
  rw [show 9*(m:ℝ)/32-5*(m:ℝ)/16=-(m:ℝ)/32 by ring] at K
  exact K

theorem mu_compl_tail (m : ℕ) :
    mass (mu m) (event m)ᶜ ≤ Real.exp (-(m:ℝ)/32) := by
  have H := mass_markov (mu_full m).1 (event m)ᶜ (fun x=>Real.exp ((-1/2)*score x))
    (Real.exp (-5*(m:ℝ)/16)) (fun _=> (Real.exp_pos _).le) (by
      intro x hx
      apply Real.exp_le_exp.mpr
      change ¬5*(m:ℝ)/8≤score x at hx
      linarith [lt_of_not_ge hx])
  rw [score_mgf] at H
  have P : ((1-(3:ℝ)/4)+(3/4)*Real.exp (-1/2))^m≤Real.exp (-11*(m:ℝ)/32) := by
    rw [show -11*(m:ℝ)/32=(m:ℝ)*(-11/32) by ring,Real.exp_nat_mul]
    apply pow_le_pow_left₀
    · positivity
    · linarith [chernoff_bias]
  have K := (le_div_iff₀ (Real.exp_pos (-5*(m:ℝ)/16))).2 (H.trans P)
  rw [←Real.exp_sub] at K
  rw [show -11*(m:ℝ)/32- -5*(m:ℝ)/16=-(m:ℝ)/32 by ring] at K
  exact K

theorem mu_event_lower (m : ℕ) :
    1-Real.exp (-(m:ℝ)/32) ≤ mass (mu m) (event m) := by
  have H := mu_compl_tail m
  rw [mass_compl (mu_full m).1] at H
  linarith

theorem nu_phi_upper (m : ℕ) :
    expect (nu m) phi ≤ (m:ℝ)*Real.exp (-(m:ℝ)/32) := by
  have H := expect_mono (nu_full m).1 (phi_le_event (m:=m))
  rw [expect_indicator_const] at H
  exact H.trans (mul_le_mul_of_nonneg_left (nu_tail m) (Nat.cast_nonneg m))

end
end Kontorovich

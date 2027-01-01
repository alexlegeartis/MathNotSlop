import Jacobi
import Unified
open MeasureTheory Set Filter Polynomial Finset
namespace JacobiQuad
noncomputable section
open Classical

def J2 (A B : ℝ) : ℝ[X] :=
  X^2-C (2*(A+1)/(A+B+2))*X+C (A*(A+1)/((A+B+1)*(A+B+2)))

lemma J2_eval (A B t : ℝ) : (J2 A B).eval t =
    t^2-2*(A+1)/(A+B+2)*t + A*(A+1)/((A+B+1)*(A+B+2)) := by
  unfold J2; simp

lemma shifted_two (A B : ℝ) (ha : 0<A) (hb : 0<B) :
    shifted A B 2=C (((A+B+1)*(A+B+2))/2)*J2 A B := by
  apply eq_of_infinite_eval_eq
  have H (t : ℝ) : (shifted A B 2).eval t=
      (C (((A+B+1)*(A+B+2))/2)*J2 A B).eval t := by
    rw [eval_mul,eval_C,J2_eval]
    unfold shifted
    simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_neg,eval_X,eval_sub,eval_one]
    norm_num [chooseR,Finset.sum_range_succ,Finset.prod_range_succ]
    field_simp
    <;> ring
  have he : {t : ℝ | (shifted A B 2).eval t =
      (C (((A+B+1)*(A+B+2))/2)*J2 A B).eval t}=Set.univ := by ext t; simp [H]
  rw [he]
  exact Set.infinite_univ

lemma monic_J2 (A B : ℝ) : (J2 A B).Monic := by
  have hd : (C (2*(A+1)/(A+B+2))*X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X.le
  have H : (C (2*(A+1)/(A+B+2))*X : ℝ[X]).natDegree < (X^2 : ℝ[X]).natDegree := by
    rw [natDegree_X_pow]
    omega
  have hc : (X^2-C (2*(A+1)/(A+B+2))*X : ℝ[X]).Monic :=
    (monic_X.pow 2).sub_of_left (degree_lt_degree H)
  unfold J2
  apply hc.add_of_left
  apply degree_lt_degree
  rw [natDegree_C,natDegree_sub_eq_left_of_natDegree_lt H,natDegree_X_pow]
  decide

lemma rp_two {A B : ℝ} (ha : 0<A) (hb : 0<B) (J : JacobiData A B 2) :
    rp J.p=J2 A B := by
  obtain ⟨c,hc,he⟩ := J.p_factor
  have H := shifted_two A B ha hb
  rw [he] at H
  have eqc : c=((A+B+1)*(A+B+2))/2 := by
    have H' := congrArg Polynomial.leadingCoeff H
    simpa only [leadingCoeff_mul,leadingCoeff_C,(rp_monic J.p).leadingCoeff,(monic_J2 A B).leadingCoeff,mul_one] using H'
  rw [← eqc] at H
  exact mul_left_cancel₀ (C_ne_zero.mpr hc) H

lemma quad_expect (D : BetaFacts) {A B u : ℝ} (ha : 0<A+u) (hb : 0<B+u) :
    (∫ x,(J2 A B).eval x ∂mu (A+u) (B+u)) =
      ((A+u)*(A+u+1)/((A+B+2*u)*(A+B+2*u+1)) -
        2*(A+1)/(A+B+2)*((A+u)/(A+B+2*u)) +
        A*(A+1)/((A+B+1)*(A+B+2))) * mass (A+u) (B+u) := by
  have I := beta_interval D ha hb
  have I1 : Integrable (fun x : ℝ=>x) (mu (A+u) (B+u)) := by
    exact (poly_integrable I X).congr (Filter.Eventually.of_forall fun x=>by dsimp; rw [eval_X])
  have I2 : Integrable (fun x : ℝ=>x^2) (mu (A+u) (B+u)) := by
    exact (poly_integrable I (X^2)).congr (Filter.Eventually.of_forall fun x=>by dsimp; rw [eval_pow,eval_X])
  letI := I.finite
  have I3 : Integrable (fun _x : ℝ=> A*(A+1)/((A+B+1)*(A+B+2))) (mu (A+u) (B+u)) :=
    integrable_const _
  simp only [J2_eval]
  have H1 := integral_add (I2.sub (I1.const_mul (2*(A+1)/(A+B+2)))) I3
  have H2 := integral_sub I2 (I1.const_mul (2*(A+1)/(A+B+2)))
  dsimp only [Pi.add_apply,Pi.sub_apply] at H1 H2
  rw [H1,H2,integral_const_mul,D.second _ _ ha hb,D.first _ _ ha hb]
  have E : (∫ _x : ℝ, A*(A+1)/((A+B+1)*(A+B+2)) ∂mu (A+u) (B+u)) =
      (A*(A+1)/((A+B+1)*(A+B+2)))*mass (A+u) (B+u) := by
    unfold mass
    rw [← integral_const_mul]
    simp
  rw [E,show A+u+(B+u)=A+B+2*u by ring]
  ring

end
end JacobiQuad

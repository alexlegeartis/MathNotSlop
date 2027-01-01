import Jet
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
open MvPolynomial Finset
open scoped BigOperators Classical
namespace GS
noncomputable section
lemma radial_factor (d : ℕ) (j:Fin d) :
    radial (fun _=>1) (factor d j)=1-Polynomial.C (d:ℝ)*Polynomial.X := by
  simp [factor]
theorem radial_Q {d:ℕ} (hd:0<d) :
    radial (fun _=>1) (Q d)=(1-Polynomial.C (d:ℝ)*Polynomial.X)^(d-1) := by
  unfold Q
  simp only [map_mul,map_sum,map_prod,radial_C,radial_factor,prod_const,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul]
  have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  rw [←mul_assoc,←map_natCast (Polynomial.C : ℝ→+* Polynomial ℝ) d,←map_mul]
  simp [hd']
lemma eval_Q_radial {d:ℕ} (hd:0<d) (t:ℝ) :
    Expr.atRad (fun _=>1) t (Q d)=(1-(d:ℝ)*t)^(d-1) := by
  rw [←radial_eval,radial_Q hd]
  simp
lemma Q_radial_pos {d:ℕ} (hd:0<d) : ∀ t∈Set.Ioo 0 (1/(d:ℝ)),0<Expr.atRad (fun _=>1) t (Q d) := by
  intro t ht
  rw [eval_Q_radial hd]
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have H := (lt_div_iff₀ hd').mp ht.2
  exact pow_pos (by linarith [H,mul_comm (d:ℝ) t]) _
lemma Q_double {d:ℕ} (hd:3≤d) :
    (Polynomial.X-Polynomial.C (1/(d:ℝ)))^2∣radial (fun _=>1) (Q d) := by
  have hD:0<d:=by omega
  have hd':(d:ℝ)≠0:=by exact_mod_cast hD.ne'
  have H : (1-Polynomial.C (d:ℝ)*Polynomial.X : Polynomial ℝ) =
      Polynomial.C (- (d:ℝ))*(Polynomial.X-Polynomial.C (1/(d:ℝ))) := by
    rw [mul_sub,←Polynomial.C_mul]
    have h : -(d:ℝ)*(1/(d:ℝ)) = -1 := by field_simp
    simp only [h,Polynomial.C_neg,Polynomial.C_1]
    ring
  rw [radial_Q hD,H,mul_pow,show d-1=2+(d-3) by omega,pow_add _ 2 (d-3)]
  exact ⟨(Polynomial.C (-(d:ℝ)))^(2+(d-3))*(Polynomial.X-Polynomial.C (1/(d:ℝ)))^(d-3), by ring⟩

/-- Explicit low-dimensional denominators. -/
def A : MvPolynomial (Fin 3) ℝ := 1-2*(X 0+X 1+X 2)+3*(X 0*X 1+X 0*X 2+X 1*X 2)
def B : MvPolynomial (Fin 3) ℝ := 1-X 0-X 1-X 2+4*(X 0*X 1*X 2)
def C3 : MvPolynomial (Fin 3) ℝ := 1-X 0-X 1-X 0*X 2-X 1*X 2+4*(X 0*X 1*X 2)
lemma erase3_0 : (univ.erase (0:Fin 3))={1,2} := by decide
lemma erase3_1 : (univ.erase (1:Fin 3))={0,2} := by decide
lemma erase3_2 : (univ.erase (2:Fin 3))={0,1} := by decide
lemma erase2_0 : (univ.erase (0:Fin 2))={1} := by decide
lemma erase2_1 : (univ.erase (1:Fin 2))={0} := by decide
lemma Q3_eq_A : Q 3=A := by
  unfold Q A
  rw [Fin.sum_univ_three]
  rw [erase3_0,erase3_1,erase3_2]
  simp [factor,prod_insert,show (1:Fin 3)≠2 by decide,show (0:Fin 3)≠2 by decide,show (0:Fin 3)≠1 by decide]
  have hc : (C (3:ℝ):MvPolynomial (Fin 3) ℝ)=3 := map_ofNat C 3
  have H : (C ((3:ℝ)⁻¹):MvPolynomial (Fin 3) ℝ)*3=1 := by rw [←hc,←map_mul]; norm_num
  simp only [hc]
  linear_combination (1-2*(X 0+X 1+X 2)+3*(X 0*X 1+X 0*X 2+X 1*X 2))*H
lemma Q2_eq : Q 2=1-X 0-X 1 := by
  unfold Q
  rw [Fin.sum_univ_two,erase2_0,erase2_1]
  simp [factor]
  have hc : (C (2:ℝ):MvPolynomial (Fin 2) ℝ)=2 := map_ofNat C 2
  have H : (C ((2:ℝ)⁻¹):MvPolynomial (Fin 2) ℝ)*2=1 := by rw [←hc,←map_mul]; norm_num
  simp only [hc]
  linear_combination (1-X 0-X 1)*H

lemma radial_B : radial (fun _=>1) B=(1-2*Polynomial.X)^2*(1+Polynomial.X) := by
  unfold B
  have h4 : radial (fun _ : Fin 3=>1) (4:MvPolynomial (Fin 3) ℝ)=4 := map_ofNat _ 4
  simp [radial_X,h4]
  ring
def wc (i:Fin 3) : ℝ := if i=2 then 2 else 1
lemma wc_pos : ∀ i,0<wc i := by intro i; fin_cases i <;> norm_num [wc,Fin.ext_iff]
lemma radial_C3 : radial wc C3=(1-2*Polynomial.X)^2*(1+2*Polynomial.X) := by
  unfold C3
  have h4 : radial wc (4:MvPolynomial (Fin 3) ℝ)=4 := map_ofNat _ 4
  have h2 : Polynomial.C (2:ℝ)=2 := map_ofNat Polynomial.C 2
  norm_num [wc,radial_X,h4,h2,Fin.ext_iff]
  ring
lemma half_factor : (1-2*Polynomial.X : Polynomial ℝ) = -2*(Polynomial.X-Polynomial.C (1/2)) := by
  have H : Polynomial.C (1/2:ℝ)*2=1 := by
    rw [←map_ofNat (Polynomial.C : ℝ→+* Polynomial ℝ) 2,←map_mul]
    norm_num
  calc
    _ = -2*Polynomial.X+1 := by ring
    _ = _ := by rw [mul_sub]; linear_combination -H
lemma B_double : (Polynomial.X-Polynomial.C (1/2))^2∣radial (fun _=>1) B := by
  rw [radial_B,half_factor,mul_pow]
  exact ⟨(-2)^2*(1+Polynomial.X),by ring⟩
lemma C3_double : (Polynomial.X-Polynomial.C (1/2))^2∣radial wc C3 := by
  rw [radial_C3,half_factor,mul_pow]
  exact ⟨(-2)^2*(1+2*Polynomial.X),by ring⟩
lemma B_pos : ∀ t∈Set.Ioo 0 (1/2:ℝ),0<Expr.atRad (fun _=>1) t B := by
  intro t ht
  rw [←radial_eval,radial_B]
  simp
  exact mul_pos (pow_pos (by linarith [ht.2]) _) (by linarith [ht.1])
lemma C3_pos : ∀ t∈Set.Ioo 0 (1/2:ℝ),0<Expr.atRad wc t C3 := by
  intro t ht
  rw [←radial_eval,radial_C3]
  simp
  exact mul_pos (pow_pos (by linarith [ht.2]) _) (by linarith [ht.1])

/-- Degree bounds using explicit variable counts. -/
abbrev P3 := MvPolynomial (Fin 3) ℝ
lemma variable_degree_three (i:Fin 3) : (X 0*X 1*X 2 : P3).degreeOf i≤1 := by
  refine (degreeOf_mul_le i (X 0*X 1 : P3) (X 2)).trans ?_
  refine (add_le_add (degreeOf_mul_le i (X 0:P3) (X 1)) le_rfl).trans ?_
  simp only [degreeOf_X]
  fin_cases i <;> decide
lemma variable_degree_two (i j k:Fin 3) (hjk:j≠k) :
    (X j*X k:P3).degreeOf i≤1 := by
  refine (degreeOf_mul_le _ _ _).trans ?_
  simp only [degreeOf_X]
  by_cases h : i=j
  · subst i; simp [hjk]
  · simp [h]
    split <;> omega
lemma degOne (i:Fin 3):(1:P3).degreeOf i≤1 := by simp
lemma degX (i j:Fin 3):(X j:P3).degreeOf i≤1 := by
  rw [degreeOf_X]; split <;> omega
lemma degSub (i:Fin 3) {p q:P3} (hp:p.degreeOf i≤1) (hq:q.degreeOf i≤1) :
    (p-q).degreeOf i≤1 := (degreeOf_sub_le _ _ _).trans (max_le hp hq)
lemma degAdd (i:Fin 3) {p q:P3} (hp:p.degreeOf i≤1) (hq:q.degreeOf i≤1) :
    (p+q).degreeOf i≤1 := (degreeOf_add_le _ _ _).trans (max_le hp hq)
lemma degTriple (i:Fin 3): (4*(X 0*X 1*X 2):P3).degreeOf i≤1 := by
  rw [←map_ofNat (C:ℝ→+* P3) 4]
  exact (degreeOf_C_mul_le _ _ _).trans (variable_degree_three i)
lemma B_degree (i:Fin 3) : B.degreeOf i≤1 := by
  unfold B
  exact degAdd i (degSub i (degSub i (degSub i (degOne i) (degX i 0)) (degX i 1)) (degX i 2)) (degTriple i)
lemma C3_degree (i:Fin 3) : C3.degreeOf i≤1 := by
  unfold C3
  exact degAdd i (degSub i (degSub i (degSub i (degSub i (degOne i) (degX i 0)) (degX i 1))
    (variable_degree_two i 0 2 (by decide))) (variable_degree_two i 1 2 (by decide))) (degTriple i)
lemma B_irreducible : Irreducible B := by
  apply irreducible_axis_test (a:=fun _=>1/2) B_degree
  · simp [B]
  · intro i; fin_cases i <;> norm_num [axis,B,Fin.ext_iff]
  · intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [axes,B,Fin.ext_iff] at *
  · exact ⟨0,1,by decide⟩
lemma C3_irreducible : Irreducible C3 := by
  apply irreducible_axis_test (a:=fun i=>wc i/2) C3_degree
  · simp [C3]
  · intro i; fin_cases i <;> norm_num [axis,C3,wc,Fin.ext_iff]
  · intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [axes,C3,wc,Fin.ext_iff] at *
  · exact ⟨0,1,by decide⟩
#print axioms Q_double
#print axioms Q3_eq_A
#print axioms B_irreducible
#print axioms C3_irreducible
end
end GS

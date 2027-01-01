import Obstruction
import Family
import Walk
import Ray
open MvPolynomial Finset
open scoped BigOperators Classical
namespace GS
noncomputable section

def recip {σ : Type*} (q:MvPolynomial σ ℝ) : PS σ := (lift q)⁻¹
lemma recip_eq {σ:Type*} (q:MvPolynomial σ ℝ) (hq:MvPolynomial.eval (fun _=>0) q≠0) :
    lift q*recip q=1 := MvPowerSeries.mul_inv_cancel _ (by change cc (lift q)≠0; rw [cc_lift]; exact hq)

theorem no_walk_Q {d:ℕ} (hd:3≤d) :
    ¬RealRat (recip (Q d)) ∧ ¬NRat (recip (Q d)) ∧ ¬Nonempty (Walk (recip (Q d))) := by
  have hd':0<d:=by omega
  have H := reciprocal_obstruction (Q d) (fun _=>1) (fun _=>zero_lt_one)
    (1/(d:ℝ)) (by positivity) (Q_irreducible (by omega)) (Q_radial_pos hd') (Q_double hd)
    (recip (Q d)) (recip_eq _ (by rw [eval_Q_zero hd']; norm_num))
  exact ⟨H,fun h=>H h.real,fun ⟨w⟩=>H w.realRat⟩

/-- Literal Gessel 2023 question for A. -/
theorem gessel_question : ¬NRat (recip A) := by
  rw [←Q3_eq_A]
  exact (no_walk_Q (d:=3) le_rfl).2.1
theorem A_no_real_walk : ¬Nonempty (Walk (recip A)) := by
  rw [←Q3_eq_A]; exact (no_walk_Q (d:=3) le_rfl).2.2

theorem B_no_real : ¬RealRat (recip B) ∧ ¬NRat (recip B) ∧ ¬Nonempty (Walk (recip B)) := by
  have H:=reciprocal_obstruction B (fun _=>1) (fun _=>zero_lt_one) (1/2) (by norm_num)
    B_irreducible B_pos B_double (recip B) (recip_eq _ (by simp [B]))
  exact ⟨H,fun h=>H h.real,fun ⟨w⟩=>H w.realRat⟩
theorem C_no_real : ¬RealRat (recip C3) ∧ ¬NRat (recip C3) ∧ ¬Nonempty (Walk (recip C3)) := by
  have H:=reciprocal_obstruction C3 wc wc_pos (1/2) (by norm_num)
    C3_irreducible C3_pos C3_double (recip C3) (recip_eq _ (by simp [C3]))
  exact ⟨H,fun h=>H h.real,fun ⟨w⟩=>H w.realRat⟩

lemma lift_Q2 : lift (Q 2)=1-MvPowerSeries.X (0:Fin 2)-MvPowerSeries.X 1 := by
  rw [Q2_eq,map_sub,map_sub,map_one]
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply,MvPolynomial.coe_X]

/-- A one-state witness at d=2. -/
theorem Q2_NRat : NRat (recip (Q 2)) := by
  rw [recip,lift_Q2,sub_sub]
  exact NRat.from_sum_vars 0 1

theorem Q2_walk : Nonempty (Walk (recip (Q 2))) := by
  let f:=recip (Q 2)
  let a : Arrow (Fin 2) := ⟨1,zero_le_one,[0],by simp⟩
  let b : Arrow (Fin 2) := ⟨1,zero_le_one,[1],by simp⟩
  have H:lift (Q 2)*f=1 := recip_eq _ (by rw [eval_Q_zero (d:=2) (by decide)]; norm_num)
  have heq : f=1+(MvPowerSeries.X (0:Fin 2)+MvPowerSeries.X 1)*f := by
    rw [lift_Q2] at H
    linear_combination H
  refine ⟨⟨1,fun _=>1,fun _=>1,fun _=>zero_le_one,fun _=>zero_le_one,
    fun _ _=>[a,b],fun _=>f,?_,?_⟩⟩
  · intro i
    simpa [arrows,wordSeries,a,b,Fin.sum_univ_one] using heq
  · simp [Fin.sum_univ_one,f]

/-- Every convergent finite nonnegative walk obeys the precise general
    reduced-denominator obstruction used in the paper. -/
theorem walk_simple_factor {σ:Type*} (f:PS σ) (W:Walk f)
    (P D q:MvPolynomial σ ℝ) (hId:lift D*f=lift P)
    (hP:P≠0) (hirr:Irreducible q) (hq:q∣D) (hno:¬q∣P)
    (w:σ→ℝ) (hw:∀ i,0<w i) (R:ℝ) (hR:0<R)
    (hc:RayConverges f w R) :
    ¬(Polynomial.X-Polynomial.C R)^2∣radial w q :=
  fun h=>ray_factor_obstruction f W.realRat P D q hId hP hirr.prime hq hno w hw R hR hc h

#print axioms walk_simple_factor
#print axioms no_walk_Q
#print axioms gessel_question
#print axioms A_no_real_walk
#print axioms B_no_real
#print axioms C_no_real
#print axioms Q2_NRat
#print axioms Q2_walk
end
end GS

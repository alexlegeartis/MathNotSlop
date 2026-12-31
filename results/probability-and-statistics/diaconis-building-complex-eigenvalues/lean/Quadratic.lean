import PolynomialProof
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Support

namespace DB
open Polynomial
noncomputable section
set_option linter.unusedSimpArgs false

/-- A real root can be divided out, preserving the other roots. -/
theorem remove_root (p:ℝ[X]) (a:ℝ) (ha:p.IsRoot a) (hp:p≠0) :
    ∃ q:ℝ[X], p=(X-C a)*q ∧ q≠0 ∧ q.natDegree+1=p.natDegree ∧
      ∀ b:ℝ,b≠a→p.IsRoot b→q.IsRoot b := by
  obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr ha
  have hn:q≠0:=by intro he; exact hp (by simp [hq,he])
  have hd:p.natDegree=1+q.natDegree:=by
    rw [hq,natDegree_mul (X_sub_C_ne_zero a) hn,natDegree_X_sub_C]
  refine ⟨q,hq,hn,by omega,?_⟩
  intro b hba hb
  change p.eval b=0 at hb
  rw [hq,eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero] at hb
  exact hb.resolve_left (sub_ne_zero.mpr hba)

theorem pR_ne : pR≠0 := by
  intro h; have hd:=deg_pR; rw [h,natDegree_zero] at hd; omega

/-- After three distinct real roots, the remaining real factor is
quadratic. A real root of that factor would contradict the already
checked negative Laguerre expression. -/
theorem real_quadratic_factor :
    ∃ a b c:ℝ, ∃ q:ℝ[X],
      pR=(X-C a)*((X-C b)*((X-C c)*q)) ∧ q.natDegree=2 ∧ ¬q.Splits := by
  obtain ⟨a,b,c,hab,hbc,ha,hb,hc⟩:=three_real
  have hr (x:ℝ) (hx:Q x=0) : pR.IsRoot x:=by simpa only [IsRoot,eval_pR] using hx
  obtain ⟨q1,hq1,hn1,hd1,hr1⟩:=remove_root pR a (hr a ha) pR_ne
  obtain ⟨q2,hq2,hn2,hd2,hr2⟩:=remove_root q1 b (hr1 b hab.ne.symm (hr b hb)) hn1
  obtain ⟨q3,hq3,hn3,hd3,hr3⟩:=remove_root q2 c (hr2 c hbc.ne.symm (hr1 c (hab.trans hbc).ne.symm (hr c hc))) hn2
  have he:pR=(X-C a)*((X-C b)*((X-C c)*q3)):=by rw [hq1,hq2,hq3]
  have hdeg:q3.natDegree=2:=by have hp:=deg_pR; omega
  refine ⟨a,b,c,q3,he,hdeg,?_⟩
  intro hs
  have hp:pR.Splits:=he ▸ (Splits.X_sub_C a).mul ((Splits.X_sub_C b).mul ((Splits.X_sub_C c).mul hs))
  have hl:=laguerre_splits hp (1/2)
  rw [laguerre_negative] at hl
  norm_num at hl

/-- A quadratic polynomial not splitting over the reals has a
nonreal complex root; direct discriminant proof. -/
theorem nonreal_quadratic (q:ℝ[X]) (hd:q.natDegree=2) (hs:¬q.Splits) :
    ∃ z:ℂ,z.im≠0 ∧ (q.map Complex.ofRealHom).eval z=0 := by
  let A:=q.coeff 2
  let B:=q.coeff 1
  let C0:=q.coeff 0
  have hA:A≠0:=by
    change q.coeff 2≠0
    rw [←hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hd)
  have he:q=C A*X^2+C B*X+C C0:=by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow,hd]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,mul_one]
    dsimp [A,B,C0]
    ring
  let D:=B^2-4*A*C0
  have hD:D<0:=by
    by_contra! hD
    let x:=(-B+Real.sqrt D)/(2*A)
    have hsq:=Real.sq_sqrt hD
    have hx:A*x^2+B*x+C0=0:=by
      dsimp [x]
      field_simp
      dsimp [D] at hsq
      nlinarith
    apply hs
    apply Splits.of_natDegree_eq_two hd (x:=x)
    rw [he]
    simpa only [eval_add,eval_mul,eval_C,eval_pow,eval_X] using hx
  let z:ℂ:=⟨(-B)/(2*A), Real.sqrt (-D)/(2*A)⟩
  have hzi:z.im≠0:=by
    change Real.sqrt (-D)/(2*A)≠0
    exact div_ne_zero (ne_of_gt (Real.sqrt_pos.2 (by linarith))) (mul_ne_zero (by norm_num) hA)
  refine ⟨z,hzi,?_⟩
  rw [he]
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  have hsq:=Real.sq_sqrt (show 0≤-D by linarith)
  apply Complex.ext
  · simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,pow_two,zero_mul,sub_zero]
    dsimp [z]
    field_simp
    dsimp [D] at hsq
    nlinarith
  · simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.zero_im,pow_two,zero_mul,add_zero]
    dsimp [z]
    field_simp
    ring

theorem exists_nonreal_direct : ∃ z:ℂ,z.im≠0∧Q z=0 := by
  obtain ⟨a,b,c,q,he,hd,hs⟩:=real_quadratic_factor
  obtain ⟨z,hzi,hz⟩:=nonreal_quadratic q hd hs
  refine ⟨z,hzi,?_⟩
  rw [←eval_pC,pC,he]
  simp only [Polynomial.map_mul,eval_mul,hz,mul_zero]

end
end DB

import Assembly
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Polynomial Classical
open scoped BigOperators
namespace CMP

/-- The minimum number of dyadic precision bits needed to round a positive
tolerance down. The dyadic bracket loses less than a factor two (unless
the original tolerance is at least one, when zero bits suffice). -/
lemma dyadic_exists (eps:ℝ) (heps:0<eps) :
    ∃ s:ℕ,(2:ℝ)⁻¹^s ≤ eps := by
  obtain ⟨s,hs⟩:=exists_pow_lt_of_lt_one heps (show (2:ℝ)⁻¹<1 by norm_num)
  exact ⟨s,hs.le⟩

def precisionBits (eps:ℝ) (heps:0<eps) : ℕ := Nat.find (dyadic_exists eps heps)

lemma dyadic_bracket (eps:ℝ) (heps:0<eps) :
    (2:ℝ)⁻¹^(precisionBits eps heps) ≤ eps ∧
    (precisionBits eps heps=0 ∨ eps<2*(2:ℝ)⁻¹^(precisionBits eps heps)) := by
  refine ⟨?_,?_⟩
  · unfold precisionBits
    exact Nat.find_spec (dyadic_exists eps heps)
  ·
    let s:=precisionBits eps heps
    by_cases hz:s=0
    · exact Or.inl hz
    · right
      have hs:0<s:=Nat.pos_of_ne_zero hz
      have hmin:=Nat.find_min (dyadic_exists eps heps) (show s-1<s by omega)
      have hh:eps<(2:ℝ)⁻¹^(s-1):=lt_of_not_ge hmin
      have he:(2:ℝ)⁻¹^(s-1)=2*(2:ℝ)⁻¹^s := by
        conv_rhs => rw [←Nat.sub_add_cancel (show 1 ≤ s from hs),pow_succ]
        ring
      rwa [he] at hh

/-- Pinned note Theorem 1, with an actual nonnegative-coefficient ordinary
polynomial as the uniform bit-charge majorant, for every order and every
sorted rational dataset. The four known algorithmic interfaces are
explicit typed hypotheses, not axioms and not new interpolation claims. -/
theorem vertical_distance_polynomial {S:SignTest} (R:KnownRootComplexity S)
    (A:RationalPrimitives) (I:KnownInverse) (G:KnownGLS)
    (KS:KnownSource) (PL:KnownPolynomialInterpolation) :
    ∃ P:ℕ[X],∀ n k (x y:QV n) (B s:ℕ), StrictMono x→0<k→
      (∀ j,Fits (x j) B)→(∀ j,Fits (y j) B)→
      ∃ q:ℚ,∃ steps:ℕ,
        |(q:ℝ)-delta k x (rvec y)| ≤ (2:ℝ)⁻¹^s ∧
        steps ≤ P.eval (n+k+B+s) := by
  obtain ⟨Q,hQ⟩:=all_sorted_polytime R A.opBound I G KS PL
  refine ⟨Q.toPolynomial,?_⟩
  intro n k x y B s hx hk hxb hyb
  obtain ⟨Ans,hAns⟩:=hQ n k x y B s hx hk hxb hyb
  exact ⟨Ans.value,Ans.steps,Ans.correct,by rw [Budget.polynomial_eval]; exact hAns⟩

/-- Exact original 2014 Future Work question: arbitrary enumerated rational
point sets, positive order, and dyadic precision. NO excludes actual
interpolation; YES yields genuine real k-monotone interpolation after a
vertical perturbation of each point at most the tolerance. No statement
about deciding exact membership or certifying an SDP is made. -/
theorem original_question_polynomial {S:SignTest} (R:KnownRootComplexity S)
    (A:RationalPrimitives) (I:KnownInverse) (G:KnownGLS)
    (KS:KnownSource) (PL:KnownPolynomialInterpolation) :
    ∃ P:ℕ[X],∀ n k (x y:QV n) (B s:ℕ),0<k→
      (∀ j,Fits (x j) B)→(∀ j,Fits (y j) B)→
      ∃ ans:Bool,∃ steps:ℕ,
        ValidAnswer k x (rvec y) ((2:ℝ)⁻¹^s) ans ∧ steps ≤ P.eval (n+k+B+s) := by
  obtain ⟨Q,hQ⟩:=original_all_points R A.opBound I G KS PL
  refine ⟨Q.toPolynomial,?_⟩
  intro n k x y B s hk hxb hyb
  obtain ⟨a,c,h,ht⟩:=hQ n k x y B s hk hxb hyb
  exact ⟨a,c,h,by rw [Budget.polynomial_eval]; exact ht⟩

/-- Arbitrary tolerance via its minimal dyadic precision. The bracket above
gives exactly the logarithmic dependence on reciprocal accuracy. The
tolerance parameter can be supplied as a requested dyadic precision, as
usual for the bit model. -/
theorem original_positive_tolerance {S:SignTest} (R:KnownRootComplexity S)
    (A:RationalPrimitives) (I:KnownInverse) (G:KnownGLS)
    (KS:KnownSource) (PL:KnownPolynomialInterpolation) :
    ∃ P:ℕ[X],∀ n k (x y:QV n) (B:ℕ) (eps:ℝ) (heps:0<eps),0<k→
      (∀ j,Fits (x j) B)→(∀ j,Fits (y j) B)→
      ∃ ans:Bool,∃ steps:ℕ,
        ValidAnswer k x (rvec y) eps ans ∧ steps ≤ P.eval (n+k+B+precisionBits eps heps) := by
  obtain ⟨P,hP⟩:=original_question_polynomial R A I G KS PL
  refine ⟨P,?_⟩
  intro n k x y B eps heps hk hxb hyb
  obtain ⟨ans,steps,h,ht⟩:=hP n k x y B (precisionBits eps heps) hk hxb hyb
  exact ⟨ans,steps,valid_answer_weaken h (dyadic_bracket eps heps).1,ht⟩

#print axioms vertical_distance_polynomial
#print axioms original_question_polynomial
#print axioms original_positive_tolerance
#print axioms distance_max
#print axioms separation
#print axioms separation_bit_bound
#print axioms piece_from_coeff_table
#print axioms query_primitive_charge
#print axioms prepTime_bound
#print axioms order_one_distance
#print axioms decision_correct
#print axioms normalize_exists
#print axioms dyadic_bracket
end CMP

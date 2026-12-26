import PS.Interpolate
import PS.Existence

/-! Presutti and Stromquist (2010), Conjecture 10.1, p. 316.
The parameters in §10 are a/2 and b/2. OrderRate is defined from
weighted order comparisons on successively finer grids. -/
noncomputable section
namespace PS
open Filter Topology Round

/-- All rates of the §10 profiles, including a possibly empty first band. -/
def twoRates : Set ℝ :=
  {r | ∃ a b J, Candidate a b J ∧ OrderRate (twoBubble a b J) a b b r}

/-- The exact optimality assertion, using the finite permutation limit (3). -/
def Optimal : Prop := ∃ r ∈ twoRates, Tendsto best atTop (𝓝 r)

/-- A displayed decimal with twenty places followed by an ellipsis.
Include both endpoints to cover the ambiguous last digit. -/
def Printed (digits : ℕ) (r : ℝ) : Prop :=
  (digits : ℝ)/10^20 ≤ r ∧ r ≤ ((digits:ℝ)+1)/10^20

def Conjecture10_1 : Prop := Optimal ∧ Printed 10473602526603545023 packing

/-- No numerical approximation to a, b, or J is needed. -/
theorem candidate_rate {a b J : ℝ} (s : Candidate a b J) (r : ℝ) :
    OrderRate (twoBubble a b J) a b b r ↔ r = proposed a b J :=
  orderRate_iff s.profile s.bands r

/-- A *single* rational staircase with three positive recursion bands
beats the entire family by a uniform positive gap. Its exact rate is
computed from the finite signature. -/
theorem separation :
    ∃ (a b c : ℝ) (s : Sig) (u : ℝ → ℝ) (q : ℚ) (M : ℝ),
      Certificate a b c s ∧ Bands u a b c ∧ Profile u ∧ Fit u 0 1 s ∧
      price s a b c = q ∧ OrderRate u a b c q ∧
      (∀ r ∈ twoRates, r ≤ M) ∧ Rational.noteRate ≤ M ∧ M < q ∧ (q : ℝ) ≤ packing := by
  obtain ⟨a,b,c,u,M,h,p,_,upper,hm,hr⟩ := uniform_gain
  obtain ⟨l,m,z,t,cert,g⟩ := rational_gain p h hr
  obtain ⟨⟨q,eq⟩,_⟩ := cert.valid
  obtain ⟨v,hv,pv,fv,_,ov⟩ := cert.realized
  rw [eq] at g ov
  refine ⟨l,m,z,t,v,q,M,cert,hv,pv,fv,eq,ov,?_,hm,g,ov.le⟩
  rintro r ⟨x,y,J,s,hs⟩
  exact ((candidate_rate s r).mp hs).trans_le (upper x y J s)

theorem twoRates_nonempty : twoRates.Nonempty := by
  obtain ⟨a,b,J,_,s⟩ := candidate_exists
  exact ⟨proposed a b J,a,b,J,s,(candidate_rate s _).mpr rfl⟩

/-- Even the supremum of all the proposed rates is too small. -/
theorem supremum_lt : sSup twoRates < packing := by
  obtain ⟨_,_,_,_,_,_,M,_,_,_,_,_,_,ub,_,g,k⟩ := separation
  exact lt_of_le_of_lt (csSup_le twoRates_nonempty ub) (g.trans_le k)

theorem not_optimal : ¬ Optimal := by
  rintro ⟨r,hr,hlim⟩
  have h : BddAbove twoRates := by
    refine ⟨packing,?_⟩
    rintro x ⟨_,_,_,_,hx⟩
    exact hx.le
  have lt := (le_csSup h hr).trans_lt supremum_lt
  exact lt.ne (tendsto_nhds_unique hlim packing_limit)

/-- Independently check the two numerical versions of the prediction. -/
theorem not_printed :
    ¬ Printed 10473602526603545023 packing ∧ ¬ Printed 10472422757673209041 packing := by
  have h := Rational.note_checked.2.1.trans_le Rational.note_checked.2.2
  constructor <;> rintro ⟨_,k⟩ <;> norm_num at k h <;> linarith

theorem refutation : ¬ Conjecture10_1 := fun h => not_optimal h.1

end PS

#print axioms PS.packing_limit
#print axioms PS.orderRate_iff
#print axioms PS.Rational.note_eval
#print axioms PS.Rational.note_checked
#print axioms PS.Rational.witness_eval
#print axioms PS.Rational.witness_checked
#print axioms PS.twoRates_nonempty
#print axioms PS.separation
#print axioms PS.supremum_lt
#print axioms PS.not_optimal
#print axioms PS.not_printed
#print axioms PS.refutation

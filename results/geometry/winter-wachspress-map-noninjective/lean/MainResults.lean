import Full

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace WinterW

/-- Rationality in the actual Cartesian coordinates. -/
def RationalPoint : (k:ℕ)→Space k→Prop
  | 0=>fun v=>∃ a b c:ℚ,v=((a:ℝ),(b:ℝ),(c:ℝ))
  | k+1=>fun v=>RationalPoint k v.1∧∃ a:ℚ,v.2=(a:ℝ)

theorem pK_rational (k:ℕ)(i:Idx k):RationalPoint k (pK k i):=by
  induction k with
  | zero=>
    change RationalPoint 0 (p i)
    fin_cases i
    · exact ⟨1,1,1,by norm_num [p]⟩
    · exact ⟨1,-1,-1,by norm_num [p]⟩
    · exact ⟨-1,1,-1,by norm_num [p]⟩
    · exact ⟨-1,-1,1,by norm_num [p]⟩
    · exact ⟨0,101/100,0,by norm_num [p,hi,eta]⟩
    · exact ⟨0,-101/100,0,by norm_num [p,hi,eta]⟩
  | succ k ih=>
    rcases i with ⟨i,j⟩
    refine ⟨ih i,?_⟩
    cases j
    · exact ⟨-1,by norm_num [pK,vprod,sgn]⟩
    · exact ⟨1,by norm_num [pK,vprod,sgn]⟩

theorem qK_rational (k:ℕ)(i:Idx k):RationalPoint k (qK k i):=by
  induction k with
  | zero=>
    change RationalPoint 0 (q i)
    fin_cases i
    · exact ⟨1,0,0,by norm_num [q]⟩
    · exact ⟨0,1,0,by norm_num [q]⟩
    · exact ⟨-1,0,0,by norm_num [q]⟩
    · exact ⟨0,-1,1/4,by norm_num [q]⟩
    · exact ⟨0,0,1,by norm_num [q]⟩
    · exact ⟨0,0,-1,by norm_num [q]⟩
  | succ k ih=>
    rcases i with ⟨i,j⟩
    refine ⟨ih i,?_⟩
    cases j
    · exact ⟨-1,by norm_num [qK,vprod,sgn]⟩
    · exact ⟨1,by norm_num [qK,vprod,sgn]⟩

/-- Fully unconditional standard geometric product formula on every
finite-dimensional Lebesgue/Haar factor, with genuine polar vertex
functionals and ordinary interior nondegeneracy conditions. -/
theorem product_map_proved {E I:Type*}
    [NormedAddCommGroup E][NormedSpace ℝ E][MeasureSpace E][BorelSpace E]
    [FiniteDimensional ℝ E][Measure.IsAddHaarMeasure (volume:Measure E)]
    [Fintype I][Nonempty I]
    (a:I→E→ₗ[ℝ]ℝ)(v:I→E)(hcont:∀ i,Continuous (a i))(good:GoodEval a)
    {t:ℝ}(ht:t∈Ioo (-1) 1)(hf:∀ i,(EvalFacet a i).Nonempty)(ha:0<etotal a):
    eMap (prodEval a t) (vprod v)=(eMap a v,t):=
  product_map a v hcont good (pyramidLaw_proved (E:=E)) ht hf ha

/-- Original conjecture in its precise dimension quantifier: actual
space of real dimension d, rational vertices, corresponding actual
faces, and actual map not injective on the interior. -/
theorem counterexample_in_dimension (d:ℕ)(hd:3≤d):
    let k:=d-3
    Module.finrank ℝ (Space k)=d ∧
    (∀ i:Idx k,RationalPoint k (pK k i)∧RationalPoint k (qK k i))∧
    (PK k).extremePoints ℝ=range (pK k) ∧ (QK k).extremePoints ℝ=range (qK k) ∧
    (∀ F:Set (Idx k),MaxLabels (scoreK k (pK k)) F↔MaxLabels (scoreK k (qK k)) F)∧
    ¬Set.InjOn (wachAt k) (interior (PK k)):=by
  let k:=d-3
  change Module.finrank ℝ (Space k)=d ∧ _
  refine ⟨?_,fun i=>⟨pK_rational k i,qK_rational k i⟩,verticesP_actual k,verticesQ_actual k,
    facesK_equiv k,noninjective_actual k⟩
  rw [dimension]
  dsimp [k]
  omega

#print axioms pK_rational
#print axioms qK_rational
#print axioms product_map_proved
#print axioms counterexample_in_dimension
end WinterW

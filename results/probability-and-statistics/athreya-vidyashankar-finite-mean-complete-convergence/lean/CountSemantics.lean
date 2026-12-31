import Ratio

set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace Branching
universe u
variable {Ω:Type u} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {A:Offspring}

lemma expOnCount_top {θ:ℝ} (hθ:0<θ):expOnCount θ ⊤=⊤:=by
  unfold expOnCount
  simp only [le_top,if_true]
  apply le_antisymm le_top
  calc
    (⊤:E)=(⨆ k:ℕ,(k:E)):=ENNReal.iSup_natCast.symm
    _≤_:=by
      apply iSup_le
      intro k
      obtain ⟨n,hn⟩:=exists_nat_ge ((k:ℝ)/(2*θ))
      have hn':(k:ℝ)≤2*θ*n:=(div_le_iff₀ (by positivity)).mp hn |>.trans_eq (mul_comm _ _)
      refine le_iSup_of_le n ?_
      rw [←ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hn'.trans (by
        simpa [mul_assoc] using (Real.two_mul_le_exp (x:=θ*(n:ℝ)))))

lemma iSup_count_nat_or_top (c:ℕ→ℕ):
    (∃ n:ℕ,(⨆ T:ℕ,(c T:E))=(n:E)) ∨ (⨆ T:ℕ,(c T:E))=⊤:=by
  classical
  by_cases h:∃ n:ℕ,∀ T,c T≤n
  · left
    let n:=Nat.find h
    have hb:∀ T,c T≤n:=Nat.find_spec h
    refine ⟨n,le_antisymm (iSup_le (fun T=>by exact_mod_cast hb T)) ?_⟩
    by_cases hn:n=0
    · simp [hn]
    · have hnot:¬∀ T,c T≤n-1:=by
        intro hh
        have hh':n≤n-1:=Nat.find_min' h hh
        omega
      push_neg at hnot
      obtain ⟨T,hT⟩:=hnot
      exact le_iSup_of_le T (by exact_mod_cast (show n≤c T by omega))
  · right
    push_neg at h
    apply le_antisymm le_top
    rw [←ENNReal.iSup_natCast]
    apply iSup_le
    intro n
    obtain ⟨T,hT⟩:=h n
    exact le_iSup_of_le T (by exact_mod_cast hT.le)

/-- The standard nonnegative extended exponential e^(θN) for N≥0;
at infinity it is infinity when θ>0. -/
def extendedExp (θ:ℝ) (N:E):E:=if N=⊤ then ⊤ else ENNReal.ofReal (Real.exp (θ*N.toReal))

lemma actual_count_exp_eq (A:Offspring) (ε:ℝ) (X:ℕ→ℕ→Ω→ℕ) (z:ℕ) (ω:Ω)
    {θ:ℝ} (hθ:0<θ):
    expOnCount θ (totalCount A ε X z ω)=extendedExp θ (totalCount A ε X z ω):=by
  rw [totalCount_iSup]
  rcases iSup_count_nat_or_top (fun T=>countMarks A ε X 0 z T ω) with ⟨n,hn⟩|ht
  · rw [hn,expOnCount_nat hθ.le]
    simp [extendedExp]
  · rw [ht,expOnCount_top hθ]
    simp [extendedExp]

/-- Both measurable count and its exact extended positive exponential. -/
lemma total_count_measurable (I:IIDArray A Ω μ) (ε:ℝ) (z:ℕ):
    Measurable (totalCount A ε I.X z):=by
  unfold totalCount
  exact Measurable.ennreal_tsum (fun i=>(measurable_of_countable (fun k:ℕ=>(k:E))).comp
    (markNat_measurable A ε I.X I.measurable_X 0 z i))

lemma extended_exp_measurable (I:IIDArray A Ω μ) (ε:ℝ) (z:ℕ) {θ:ℝ} (hθ:0<θ):
    Measurable (fun ω=>extendedExp θ (totalCount A ε I.X z ω)):=by
  have he:(fun ω=>extendedExp θ (totalCount A ε I.X z ω))=
    (fun ω=>⨆ T:ℕ,ENNReal.ofReal (Real.exp (θ*(countMarks A ε I.X 0 z T ω:ℝ)))):=by
    funext ω
    rw [←actual_count_exp_eq A ε I.X z ω hθ,totalCount_iSup,expOnCount_iSup hθ.le]
  rw [he]
  exact Measurable.iSup (fun T=>(measurable_of_countable (fun k:ℕ=>ENNReal.ofReal (Real.exp (θ*(k:ℝ))))).comp
    (count_measurable A ε I.X I.measurable_X 0 z T))

#print axioms expOnCount_top
#print axioms actual_count_exp_eq
#print axioms total_count_measurable
#print axioms extended_exp_measurable
end Branching

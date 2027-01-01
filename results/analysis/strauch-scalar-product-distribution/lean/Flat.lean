import SourceScope

open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace Strauch
noncomputable section

abbrev PolyTerms := List (ℝ × ℕ × List ℕ)
def evalPolyTerms (b : ℝ) (L : PolyTerms) (x : ℝ) : ℝ :=
  (L.map (fun c => c.1 * (x^c.2.1 * wordEval b c.2.2 x))).sum
def PGood (m : ℕ) (L : PolyTerms) : Prop := ∀ c ∈ L, WGood m c.2.2
def scalePoly (r : ℝ) (L : PolyTerms) : PolyTerms :=
  L.map (fun c => (r*c.1,c.2))

theorem evalPoly_append (b : ℝ) (L M : PolyTerms) (x : ℝ) :
    evalPolyTerms b (L++M) x = evalPolyTerms b L x + evalPolyTerms b M x := by
  simp [evalPolyTerms]

theorem evalPoly_scale (b r : ℝ) (L : PolyTerms) (x : ℝ) :
    evalPolyTerms b (scalePoly r L) x = r * evalPolyTerms b L x := by
  induction L with
  | nil => simp [evalPolyTerms,scalePoly]
  | cons c L ih =>
    simp only [scalePoly,List.map_cons,evalPolyTerms,List.sum_cons] at *
    rw [ih]
    ring

theorem PolyRep.flatten {m j : ℕ} {b : ℝ} {f : ℝ→ℝ}
    (h : PolyRep m j b f) :
    ∃ L : PolyTerms, PGood m L ∧ EqOn f (evalPolyTerms b L) (cell j) := by
  induction h with
  | const c =>
    refine ⟨[(c,0,[])],?_,?_⟩
    · simp [PGood,WGood]
    · intro x hx; simp [evalPolyTerms,wordEval]
  | basis k w hw =>
    refine ⟨[(1,k,w)],?_,?_⟩
    · simpa [PGood] using hw
    · intro x hx; simp [evalPolyTerms]
  | add h1 h2 ih1 ih2 =>
    obtain ⟨L,hL,hEL⟩ := ih1
    obtain ⟨M,hM,hEM⟩ := ih2
    refine ⟨L++M,?_,?_⟩
    · intro c hc
      rcases List.mem_append.1 hc with h|h
      · exact hL c h
      · exact hM c h
    · intro x hx
      rw [evalPoly_append]
      exact congrArg₂ (·+·) (hEL hx) (hEM hx)
  | scale r h ih =>
    obtain ⟨L,hL,hEL⟩ := ih
    refine ⟨scalePoly r L,?_,?_⟩
    · intro c hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.1 hc
      exact hL d hd
    · intro x hx
      rw [evalPoly_scale]
      exact congrArg (r*·) (hEL hx)
  | congr h heq ih =>
    obtain ⟨L,hL,hEL⟩ := ih
    exact ⟨L,hL,heq.symm.trans hEL⟩

theorem finite_formula (P : DirichletIntegral) (U : LaplaceUniqueness) (n j : ℕ) :
    ∃ L : PolyTerms, PGood (n+1) L ∧
      EqOn (g (n+1)) (evalPolyTerms (mid j) L) (cell j) :=
  (g_poly_rep P U n j).flatten

end
end Strauch

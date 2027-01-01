import Algebraic
open scoped BigOperators
open MeasureTheory
namespace Codiff
noncomputable section

/-- An exact algebraic input: rational polynomial coefficients in ascending
order and a rational closed isolating interval. No floating-point coordinates
occur in this finite data. -/
structure AlgCode where
  coeff : List ℚ
  lo : ℚ
  hi : ℚ
deriving Inhabited

def horner (q : List ℚ) (x : ℝ) : ℝ :=
  q.foldr (fun a z => (a:ℝ)+x*z) 0

def AlgCode.rep (d : AlgCode) (x : ℝ) : Prop :=
  (d.lo:ℝ)≤x ∧ x≤(d.hi:ℝ) ∧ horner d.coeff x=0

def AlgCode.represents (d : AlgCode) (x : ℝ) : Prop :=
  d.rep x ∧ ∀ y, d.rep y → y=x

def moveExpr {V P : Type} : PExpr V P → PExpr (V ⊕ P) Empty
  | .var v => .var (.inl v)
  | .param k => .var (.inr k)
  | .const a => .const a
  | .add a b => .add (moveExpr a) (moveExpr b)
  | .sub a b => .sub (moveExpr a) (moveExpr b)
  | .mul a b => .mul (moveExpr a) (moveExpr b)

def moveForm {V P : Type} : PForm V P → PForm (V ⊕ P) Empty
  | .tru => .tru
  | .eqZero a => .eqZero (moveExpr a)
  | .geZero a => .geZero (moveExpr a)
  | .and f g => .and (moveForm f) (moveForm g)
  | .or f g => .or (moveForm f) (moveForm g)

def noParam : Empty→ℝ := Empty.elim

theorem moveExpr_eval {V P : Type} (x : V⊕P→ℝ) (e : PExpr V P) :
    (moveExpr e).eval x noParam = e.eval (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  induction e <;> simp_all [moveExpr,PExpr.eval]

theorem moveForm_sat {V P : Type} (x : V⊕P→ℝ) (f : PForm V P) :
    (moveForm f).sat x noParam ↔ f.sat (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  induction f <;> simp_all [moveForm,PForm.sat,moveExpr_eval]

def hornerExpr {V P : Type} (l : List ℚ) (e : PExpr V P) : PExpr V P :=
  l.foldr (fun a z => .add (.const a) (.mul e z)) (.const 0)

theorem hornerExpr_eval {V P : Type} (x : V→ℝ) (c : P→ℝ)
    (l : List ℚ) (e : PExpr V P) :
    (hornerExpr l e).eval x c=horner l (e.eval x c) := by
  induction l with
  | nil => simp [hornerExpr,horner,PExpr.eval]
  | cons a l ih =>
    change (a:ℝ)+e.eval x c*(hornerExpr l e).eval x c=
      (a:ℝ)+e.eval x c*horner l (e.eval x c)
    rw [ih]

def codeForm {V P : Type} (d : AlgCode) (p : P) : PForm (V⊕P) Empty :=
  let e : PExpr (V⊕P) Empty := .var (.inr p)
  .and (.geZero (.sub e (.const d.lo)))
    (.and (.geZero (.sub (.const d.hi) e))
      (.eqZero (hornerExpr d.coeff e)))

theorem codeForm_sat {V P : Type} (x : V⊕P→ℝ) (d : AlgCode) (p : P) :
    (codeForm d p).sat x noParam ↔ d.rep (x (.inr p)) := by
  simp [codeForm,PForm.sat,PExpr.eval,hornerExpr_eval,AlgCode.rep,sub_nonneg]

/-- Add isolating equations and inequalities for every input coefficient;
all remaining parameters can now be existential variables. -/
def closedForm {V P : Type} [Fintype P] (d : P→AlgCode) (f : PForm V P) :
    PForm (V⊕P) Empty :=
  .and (moveForm f) (pAll Finset.univ.toList fun p => codeForm (d p) p)

theorem closedForm_iff {V P : Type} [Fintype P] (d : P→AlgCode)
    (c : P→ℝ) (hc : ∀ p,(d p).represents (c p)) (f : PForm V P) :
    (∃ x : V⊕P→ℝ,(closedForm d f).sat x noParam) ↔
      ∃ x : V→ℝ,f.sat x c := by
  constructor
  · rintro ⟨x,hx⟩
    simp only [closedForm,PForm.sat,moveForm_sat,pAll_sat,Finset.mem_toList,
      Finset.mem_univ,true_implies,codeForm_sat] at hx
    have e : x ∘ Sum.inr=c := funext fun p => (hc p).2 _ (hx.2 p)
    exact ⟨x ∘ Sum.inl,e ▸ hx.1⟩
  · rintro ⟨x,hx⟩
    let u : V⊕P→ℝ := Sum.elim x c
    refine ⟨u,?_⟩
    simp only [closedForm,PForm.sat,moveForm_sat,pAll_sat,Finset.mem_toList,
      Finset.mem_univ,true_implies,codeForm_sat]
    exact ⟨hx,fun p => (hc p).1⟩

/-- Classical effective Tarski-Seidenberg decision on finite existential
rational polynomial formulas. This binder expresses the correctness
interface of an external decision procedure, not an implementation in Lean.
Saugata Basu, Algorithms in Real Algebraic Geometry: A Survey (2011/2014),
Sec. 2.4.2, Theorem 2.18 (real closed fields).
Finite variable enumerations are available from the Fintype argument. -/
def TarskiPrior : Prop :=
  ∀ (V : Type) [Fintype V], ∃ decide : PForm V Empty→Bool,
    ∀ f, decide f=true ↔ ∃ x : V→ℝ,f.sat x noParam

theorem decision_for_algebraic_moments (qe : TarskiPrior) (m : ℕ) :
    ∃ decide : (Param m→AlgCode)→Bool,
      ∀ (c : Coords m→ℂ) (d : Param m→AlgCode),
        (∀ p,(d p).represents (paramValue c p)) →
        (decide d=true ↔ Feasible m c) := by
  obtain ⟨dec,H⟩ := qe (Unknown m⊕Param m)
  refine ⟨fun d => dec (closedForm d (feasibilityForm m)),?_⟩
  intro c d hc
  rw [H,closedForm_iff d (paramValue c) hc,form_iff_feasible]

/-- Exact decision for the finite algebraic data after the required
degree (vanishing Fourier tail) test. No test on arbitrarily encoded
infinite measure data or efficiency bound is asserted. -/
theorem algebraic_spectral_decision (hh : HHPrior) (lk : LKPrior)
    (gen : FiniteGenPrior) (uq : FourierUnique) (qe : TarskiPrior) (m : ℕ) :
    ∃ decide : (Param m→AlgCode)→Bool,
      ∀ μ : Measure Circle, IsFiniteMeasure μ → FourierTail m μ →
      ∀ d : Param m→AlgCode, (∀ p,(d p).represents
        (paramValue (fun h => momentZ μ (h.val:ℤ)) p)) →
        (decide d=true ↔ Occurs m μ) := by
  obtain ⟨dec,H⟩ := decision_for_algebraic_moments qe m
  refine ⟨dec,?_⟩
  intro μ hμ ht d hd
  letI : IsFiniteMeasure μ := hμ
  rw [exact_feasibility hh lk gen uq, H _ _ hd]
  exact ⟨fun h => ⟨ht,h⟩,fun h => h.2⟩

end
end Codiff

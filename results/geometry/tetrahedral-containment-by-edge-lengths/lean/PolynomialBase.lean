module
public import Charts
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
@[expose] public section
open scoped Matrix BigOperators
open Matrix Finset Polynomial
namespace TetraGeom
abbrev RP := ℝ[X]
abbrev BP := RP[X]

def BidegTwo (p : BP) : Prop := p.natDegree≤2 ∧ ∀ j : ℕ,(p.coeff j).natDegree≤2
noncomputable def specialize (p : BP) (x : ℝ) : RP := p.map (Polynomial.evalRingHom x)
noncomputable def evalXY (p : BP) (x y : ℝ) : ℝ := (specialize p x).eval y
theorem evalXY_eq (p : BP) (x y : ℝ) :
    evalXY p x y=p.eval₂ (Polynomial.evalRingHom x) y := by
  rw [evalXY,specialize,eval_map]

noncomputable def innerPoly (K : Fin 3→ℝ) : RP :=
  ∑ i : Fin 3,Polynomial.C (K i)*Polynomial.X^i.val
noncomputable def assemble (K : Fin 3→Fin 3→ℝ) : BP :=
  ∑ j : Fin 3,Polynomial.C (innerPoly (fun i=>K i j))*Polynomial.X^j.val

theorem inner_degree (K : Fin 3→ℝ) : (innerPoly K).natDegree≤2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro d hd
  unfold innerPoly
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  rw [coeff_C_mul_X_pow]
  have hi' := i.isLt
  simp [show d≠i.val by omega]

theorem assemble_bideg (K : Fin 3→Fin 3→ℝ) : BidegTwo (assemble K) := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro d hd
    unfold assemble
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    rw [coeff_C_mul_X_pow]
    have hi' := i.isLt
    simp [show d≠i.val by omega]
  · intro j
    unfold assemble
    rw [Polynomial.finsetSum_coeff]
    by_cases h : j<3
    · let i : Fin 3 := ⟨j,h⟩
      rw [Finset.sum_eq_single i]
      · simp [coeff_C_mul_X_pow,i,inner_degree]
      · intro l hl hne
        rw [coeff_C_mul_X_pow]
        have hn : j≠l.val := by intro hh; exact hne (Fin.ext hh.symm)
        simp [hn]
      · simp
    · have he : ∀ i : Fin 3,(Polynomial.C (innerPoly (fun l=>K l i))*Polynomial.X^i.val).coeff j=0 := by
        intro i
        rw [coeff_C_mul_X_pow]
        have hi := i.isLt
        simp [show j≠i.val by omega]
      simp [he]

theorem inner_eval (K : Fin 3→ℝ) (x : ℝ) :
    (innerPoly K).eval x=∑ i : Fin 3,K i*x^i.val := by
  simp [innerPoly,Polynomial.eval_finsetSum,Polynomial.eval_mul]
theorem assemble_eval (K : Fin 3→Fin 3→ℝ) (x y : ℝ) :
    evalXY (assemble K) x y =
      ∑ j : Fin 3,(∑ i : Fin 3,K i j*x^i.val)*y^j.val := by
  rw [evalXY_eq]
  unfold assemble
  simp [Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,inner_eval]

#print axioms TetraGeom.assemble_bideg
#print axioms TetraGeom.assemble_eval
end TetraGeom

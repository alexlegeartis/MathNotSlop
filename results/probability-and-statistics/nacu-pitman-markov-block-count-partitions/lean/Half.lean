import Paintbox
import Nonsing
import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Data.ENNReal.Inv
open scoped ENNReal
open MeasureTheory Filter
namespace EPPF
noncomputable section

def halfMass : Mass := (fun i => if i=0 then 1/2 else 0,1/2)

theorem half_proper : ProperMass halfMass := by
  constructor
  · intro i j hij
    change (if j=0 then (1:ℝ≥0∞)/2 else 0) ≤ (if i=0 then (1:ℝ≥0∞)/2 else 0)
    by_cases hj : j=0
    · have hi : i=0 := by omega
      simp [hi,hj]
    · simp [hj]
  · have H : ∑' i, halfMass.1 i = (1:ℝ≥0∞)/2 := by
      rw [tsum_eq_single 0]
      · simp [halfMass]
      · intro i hi
        simp [halfMass,hi]
    rw [H]
    change (1:ℝ≥0∞)/2+1/2=1
    exact ENNReal.add_halves 1

def halfLaw : PaintLaw where
  μ := Measure.dirac halfMass
  prob := inferInstance
  proper := by
    rw [ae_dirac_eq]
    exact half_proper

theorem half_one : OneAtom halfLaw := by
  unfold OneAtom halfLaw
  simp only [ae_dirac_eq]
  change ¬capacity halfMass.1 2
  intro h
  have H := h 1 (by omega)
  simp [halfMass] at H

theorem half_infinite : InfiniteBlocks halfLaw := by
  unfold InfiniteBlocks halfLaw
  simp only [ae_dirac_eq]
  change 0<halfMass.2 ∨ ∀ k, capacity halfMass.1 k
  left
  norm_num [halfMass]

theorem half_p22 (P : Law) (h : Represents halfLaw P) : P.p [1,1] = 0 := by
  apply (p_zero_iff halfLaw P h _).mpr
  change ∀ᵐ s ∂Measure.dirac halfMass, ¬Eligible s [1,1]
  rw [ae_dirac_eq]
  have F : ¬capacity halfMass.1 2 := by
    intro H
    have := H 1 (by omega)
    simp [halfMass] at this
  have E : nonsing [1,1] = 2 := by
    simp [ns_cons,ns_nil]
  change ¬(capacity halfMass.1 2 ∨ (0<halfMass.2 ∧ capacity halfMass.1 (nonsing [1,1])))
  rw [E]
  exact fun H=>H.elim F (fun h=>F h.2)

def assignment : Fin ([2,0] : List ℕ).length → Option ℕ :=
  fun i => if i.val=0 then some 0 else none

theorem assignment_valid : Valid [2,0] assignment := by
  constructor
  · intro j hj
    fin_cases j <;> simp [assignment] at hj ⊢
  · intro i j a hi hj
    fin_cases i <;> fin_cases j <;> simp [assignment] at hi hj ⊢

theorem half_term_unique (f : Fin ([2,0] : List ℕ).length → Option ℕ)
    (hf : 0<term halfMass.1 halfMass.2 [2,0] f) : f=assignment := by
  classical
  unfold term at hf
  split at hf
  · rename_i h
    have H := Finset.prod_ne_zero_iff.mp hf.ne'
    have h₀ : f 0 = some 0 := by
      cases he : f 0 with
      | none =>
        have E := h.1 0 he
        norm_num at E
      | some a =>
        by_cases ha : a=0
        · simpa [ha] using he
        · have E := H 0 (Finset.mem_univ _)
          simp [he,halfMass,ha] at E
    have h₁ : f 1 = none := by
      cases he : f 1 with
      | none => rfl
      | some a =>
        by_cases ha : a=0
        · have e := h.2 0 1 0 h₀ (by simpa [ha] using he)
          exact False.elim ((by decide : (0 : Fin 2) ≠ 1) e)
        · have E := H 1 (Finset.mem_univ _)
          simp [he,halfMass,ha] at E
    funext j
    fin_cases j
    · simpa [assignment] using h₀
    · simpa [assignment] using h₁
  · exact False.elim (lt_irrefl _ hf)

theorem half_term_value : term halfMass.1 halfMass.2 [2,0] assignment = (1:ℝ≥0∞)/16 := by
  rw [term,if_pos assignment_valid]
  change (∏ i : Fin 2, (match assignment i with | none => halfMass.2 | some a => halfMass.1 a ^ (([2,0] : List ℕ)[i]+1))) = _
  rw [Fin.prod_univ_two]
  norm_num [assignment,halfMass]
  rw [← pow_succ,← ENNReal.inv_pow]
  norm_num

theorem half_p31 (P : Law) (h : Represents halfLaw P) : P.p [2,0] = 1/16 := by
  have H := h [2,0]
  change ENNReal.ofReal (P.p [2,0]) = ∫⁻ s, paint [2,0] s ∂Measure.dirac halfMass at H
  rw [lintegral_dirac _ _,paint,tsum_eq_single assignment,half_term_value] at H
  · have E := congrArg ENNReal.toReal H
    simpa [ENNReal.toReal_ofReal (P.nonneg _)] using E
  · intro f hf
    by_contra hn
    exact hf (half_term_unique f (pos_iff_ne_zero.mpr hn))
end
end EPPF

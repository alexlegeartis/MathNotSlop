import Fubini
import Mathlib.Data.Fintype.BigOperators

namespace MFC
open scoped BigOperators ENNReal Matrix
open MeasureTheory Set Matrix
noncomputable section

def word {q:ℕ} (A:Fin q→Set ℝ) (s:ℝ) : Fin q→Bool := by
  classical
  exact fun r=>decide (s∈A r)

def cell {q:ℕ} (A:Fin q→Set ℝ) (β:Fin q→Bool) : Set ℝ :=
  {s|word A s=β}

lemma cell_meas {q:ℕ} (A:Fin q→Set ℝ) (hA:∀ r,MeasurableSet (A r))
    (β:Fin q→Bool) : MeasurableSet (cell A β) := by
  classical
  have E:cell A β=⋂ r, (if β r then A r else (A r)ᶜ):=by
    ext s
    simp only [cell,mem_setOf_eq,mem_iInter]
    constructor
    · intro h r
      have hh:=congrFun h r
      cases hb:β r <;> simp [word,hb] at hh ⊢ <;> exact hh
    · intro h
      funext r
      have hh:=h r
      cases hb:β r <;> simp [word,hb] at hh ⊢ <;> exact hh
  rw [E]
  apply MeasurableSet.iInter
  intro r
  split
  · exact hA r
  · exact (hA r).compl

def test {k m q:ℕ} (mark:Fin k→Fin m) (w:Fin k→ℕ)
    (A:Fin q→Set ℝ) (z:Fin m→Fin q→ℝ) (j:Fin k) (s:ℝ) : ℝ := by
  classical
  exact ∏ r, if s∈A r then z (mark j) r ^ w j else 1

def codeval {k m q:ℕ} (mark:Fin k→Fin m) (w:Fin k→ℕ)
    (z:Fin m→Fin q→ℝ) (j:Fin k) (β:Fin q→Bool) : ℝ :=
  ∏ r, if β r then z (mark j) r^w j else 1

lemma test_word {k m q:ℕ} (mark:Fin k→Fin m) (w:Fin k→ℕ)
    (A:Fin q→Set ℝ) (z:Fin m→Fin q→ℝ) (j:Fin k) (s:ℝ) :
    test mark w A z j s=codeval mark w z j (word A s) := by
  classical
  unfold test codeval
  apply Finset.prod_congr rfl
  intro r _
  by_cases H:s∈A r <;> simp [word,H]

def OpenCube {m q:ℕ} (z:Fin m→Fin q→ℝ) : Prop :=
  ∀ j r,0<z j r ∧ z j r<1

lemma test_good {k m q:ℕ} (mark:Fin k→Fin m) (w:Fin k→ℕ)
    (A:Fin q→Set ℝ) (hA:∀ r,MeasurableSet (A r)) (z:Fin m→Fin q→ℝ) (hz:OpenCube z) :
    GoodTest (test mark w A z) := by
  classical
  constructor
  · intro j
    unfold test
    apply Finset.measurable_fun_prod
    intro r _
    exact Measurable.ite (hA r) measurable_const measurable_const
  · intro j s
    unfold test
    rw [Finset.abs_prod]
    apply Finset.prod_le_one (fun _ _=>abs_nonneg _)
    intro r _
    split
    · rw [abs_of_nonneg (pow_nonneg (hz (mark j) r).1.le _)]
      exact pow_le_one₀ (hz (mark j) r).1.le (hz (mark j) r).2.le
    · simp

def enumWords (p:ℕ) : Fin (2^p) ≃ (Fin p→Bool) :=
  Fintype.equivOfCardEq (by simp)

def cfun (p:ℕ) (A:Fin p→Set ℝ) (i l:Fin (2^p)) (s:ℝ) : ℝ :=
  (cell A (enumWords p l)).indicator (g i) s

lemma cfun_int (p:ℕ) (A:Fin p→Set ℝ) (hA:∀ r,MeasurableSet (A r))
    (i l:Fin (2^p)) : Integrable (cfun p A i l) volume :=
  (g_integrable i).indicator (cell_meas A hA _)

lemma sum_cfun (p:ℕ) (A:Fin p→Set ℝ) (i:Fin (2^p)) (s:ℝ) : ∑ l,cfun p A i l s=g i s := by
  classical
  let l0:Fin (2^p):=(enumWords p).symm (word A s)
  have E:enumWords p l0=word A s:=(enumWords p).apply_symm_apply _
  rw [Finset.sum_eq_single l0]
  · simp [cfun,cell,E]
  · intro l _ hl
    have H:s∉cell A (enumWords p l):=by
      intro H
      exact hl ((enumWords p).injective (by simpa [cell,E] using H.symm))
    simp [cfun,Set.indicator_of_notMem H]
  · simp

lemma sum_cfun_val {m:ℕ} (p:ℕ) (A:Fin p→Set ℝ) (mark:Fin (2^p)→Fin m)
    (w:Fin (2^p)→ℕ) (z:Fin m→Fin p→ℝ) (i j:Fin (2^p)) (s:ℝ) :
    ∑ l,cfun p A i l s*codeval mark w z j (enumWords p l) =
      g i s*test mark w A z j s := by
  classical
  let l0:Fin (2^p):=(enumWords p).symm (word A s)
  have E:enumWords p l0=word A s:=(enumWords p).apply_symm_apply _
  rw [Finset.sum_eq_single l0]
  · simp [cfun,cell,E,test_word]
  · intro l _ hl
    have H:s∉cell A (enumWords p l):=by
      intro H
      exact hl ((enumWords p).injective (by simpa [cell,E] using H.symm))
    simp [cfun,Set.indicator_of_notMem H]
  · simp

/-- All p-set tests factor over exactly 2^p overlapping-set membership cells.
    The columns of C sum to zero. -/
theorem cancel_p {m:ℕ} (p:ℕ) (A:Fin p→Set ℝ) (hA:∀ r,MeasurableSet (A r))
    (mark:Fin (2^p)→Fin m) (w:Fin (2^p)→ℕ) (z:Fin m→Fin p→ℝ) :
    (moment (test mark w A z)).det=0 := by
  classical
  let C:Matrix (Fin (2^p)) (Fin (2^p)) ℝ:=Matrix.of fun i l=>∫ s,cfun p A i l s
  let V:Matrix (Fin (2^p)) (Fin (2^p)) ℝ:=Matrix.of fun l j=>codeval mark w z j (enumWords p l)
  have HC:∀ i,∑ l,C i l=0:=by
    intro i
    simp only [C,Matrix.of_apply]
    rw [← integral_finsetSum _ (fun l _=>cfun_int p A hA i l)]
    simp_rw [sum_cfun p A i,int_g_zero]
  have E:moment (test mark w A z)=C*V:=by
    ext i j
    simp only [moment,Matrix.mul_apply,C,V,Matrix.of_apply]
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ (fun l _=>(cfun_int p A hA i l).mul_const _)]
    simp_rw [sum_cfun_val p A mark w z i j]
  rw [E]
  exact det_comp_zero (by positivity) C V HC

end
end MFC


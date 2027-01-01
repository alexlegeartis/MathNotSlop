import Algebra
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp

namespace MFC
open scoped BigOperators ENNReal Matrix
open MeasureTheory Set Matrix
noncomputable section

def J (i:ℕ) : Set ℝ := Ico (i:ℝ) (i+1:ℕ)
def box (k:ℕ) : Set ℝ := Ico 0 (k+1:ℕ)
def g {k:ℕ} (i:Fin k) (s:ℝ) : ℝ :=
  (J (i.val+1)).indicator (fun _=>1) s - (J 0).indicator (fun _=>1) s

lemma J_meas (i:ℕ) : MeasurableSet (J i) := measurableSet_Ico
lemma box_meas (k:ℕ) : MeasurableSet (box k) := measurableSet_Ico

lemma J_volume (i:ℕ) : volume (J i)=1 := by
  rw [J, Real.volume_Ico]
  push_cast
  norm_num

lemma g_meas {k:ℕ} (i:Fin k) : Measurable (g i) := by
  exact (measurable_const.indicator (J_meas _)).sub (measurable_const.indicator (J_meas _))

lemma g_abs {k:ℕ} (i:Fin k) (s:ℝ) : |g i s|≤1 := by
  unfold g
  by_cases H:s∈J (i.val+1) <;> by_cases K:s∈J 0 <;>
    simp [Set.indicator_of_mem,Set.indicator_of_notMem,H,K]

lemma J_subset_box {k:ℕ} {a:ℕ} (ha:a≤k) : J a⊆box k := by
  intro s hs
  unfold J at hs
  unfold box
  simp only [mem_Ico] at *
  constructor
  · exact le_trans (Nat.cast_nonneg _) hs.1
  · exact lt_of_lt_of_le hs.2 (by exact_mod_cast Nat.add_le_add_right ha 1)

lemma g_zero_outside {k:ℕ} (i:Fin k) {s:ℝ} (hs:s∉box k) : g i s=0 := by
  have H:s∉J (i.val+1):=fun h=>hs (J_subset_box i.isLt h)
  have K:s∉J 0:=fun h=>hs (J_subset_box (Nat.zero_le k) h)
  simp [g,Set.indicator_of_notMem,H,K]

lemma integrable_J (i:ℕ) : Integrable ((J i).indicator (fun _ : ℝ=> (1:ℝ))) volume := by
  rw [integrable_indicator_iff (J_meas i)]
  apply integrableOn_const <;> simp [J_volume]

lemma g_integrable {k:ℕ} (i:Fin k) : Integrable (g i) volume :=
  (integrable_J _).sub (integrable_J _)

lemma int_g_zero {k:ℕ} (i:Fin k) : ∫ s, g i s=0 := by
  unfold g
  rw [integral_sub (integrable_J _) (integrable_J _)]
  change (∫ s:ℝ, (J (i.val+1)).indicator (1:ℝ→ℝ) s) -
    (∫ s:ℝ,(J 0).indicator (1:ℝ→ℝ) s)=0
  rw [integral_indicator_one (J_meas _),integral_indicator_one (J_meas _)]
  simp [measureReal_def,J_volume]

/-- Determinant perturbation on k-dimensional real tuples. -/
def h {k:ℕ} (x:Fin k→ℝ) : ℝ := (Matrix.of fun i j=>g i (x j)).det

lemma h_meas (k:ℕ) : Measurable (@h k) := by
  unfold h
  simp_rw [Matrix.det_apply', Matrix.of_apply]
  apply Finset.measurable_fun_sum
  intro σ _
  apply Measurable.const_mul
  apply Finset.measurable_fun_prod
  intro j _
  exact (g_meas (σ j)).comp (measurable_pi_apply j)

lemma h_support {k:ℕ} (x:Fin k→ℝ) (j:Fin k) (H:x j∉box k) : h x=0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  exact g_zero_outside i H

lemma h_abs {k:ℕ} (x:Fin k→ℝ) : |h x|≤(k.factorial:ℝ) := by
  unfold h
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin k), |(↑↑(Equiv.Perm.sign σ):ℝ) * ∏ j,g (σ j) (x j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), (1:ℝ) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul,Finset.abs_prod]
      have S : |(↑↑(Equiv.Perm.sign σ):ℝ)|=1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with H|H <;> simp [H]
      rw [S,one_mul]
      exact Finset.prod_le_one (fun _ _=>abs_nonneg _) (fun j _=>g_abs (σ j) (x j))
    _ = _ := by simp [Fintype.card_perm]

/-- Bound on pairwise spread is the original stationary reference support. -/
def spread (k:ℕ) : Set (Fin k→ℝ) :=
  {x|∀ i j, |x i-x j|≤(k+2:ℕ)}

def base {k:ℕ} (x:Fin k→ℝ) : ℝ := (spread k).indicator (fun _=>1) x
def eps (k:ℕ) : ℝ := 1/(2*(k.factorial:ℝ))
def pert {k:ℕ} (x:Fin k→ℝ) : ℝ := base x + eps k*h x

lemma spread_meas (k:ℕ) : MeasurableSet (spread k) := by
  unfold spread
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>
    measurableSet_le (by fun_prop) measurable_const

lemma base_meas (k:ℕ) : Measurable (@base k) :=
  measurable_const.indicator (spread_meas k)

lemma pert_meas (k:ℕ) : Measurable (@pert k) := (base_meas k).add (measurable_const.mul (h_meas k))

lemma box_spread {k:ℕ} (x:Fin k→ℝ) (hx:∀ j,x j∈box k) : x∈spread k := by
  intro i j
  have hi:=hx i
  have hj:=hx j
  unfold box at hi hj
  simp only [mem_Ico] at hi hj
  push_cast at hi hj ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma eps_pos (k:ℕ) : 0<eps k := by
  unfold eps
  have H:(0:ℝ)<k.factorial:=by exact_mod_cast Nat.factorial_pos k
  positivity

lemma eps_h_bound {k:ℕ} (x:Fin k→ℝ) : |eps k*h x|≤1/2 := by
  rw [abs_mul,abs_of_pos (eps_pos k)]
  calc
    _ ≤ eps k * k.factorial := mul_le_mul_of_nonneg_left (h_abs x) (eps_pos k).le
    _ = 1/2 := by
      have H:(k.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
      unfold eps
      field_simp

lemma h_zero_outside_spread {k:ℕ} {x:Fin k→ℝ} (hx:x∉spread k) : h x=0 := by
  by_contra H
  apply hx
  apply box_spread
  intro j
  by_contra J
  exact H (h_support x j J)

lemma base_bound {k:ℕ} (x:Fin k→ℝ) : 0≤base x ∧ base x≤1 := by
  by_cases H:x∈spread k <;> simp [base,H,Set.indicator_of_mem,Set.indicator_of_notMem]

lemma pert_bound {k:ℕ} (x:Fin k→ℝ) : 0≤pert x ∧ pert x≤3/2 := by
  by_cases H:x∈spread k
  · have E:=abs_le.mp (eps_h_bound x)
    simp only [pert,base,Set.indicator_of_mem H]
    constructor <;> linarith [E.1,E.2]
  · norm_num [pert,base,Set.indicator_of_notMem H,h_zero_outside_spread H]

lemma pert_zero_outside {k:ℕ} {x:Fin k→ℝ} (hx:x∉spread k) : pert x=0 := by
  simp [pert,base,Set.indicator_of_notMem hx,h_zero_outside_spread hx]

def shift {k:ℕ} (t:ℝ) (x:Fin k→ℝ) : Fin k→ℝ := fun i=>x i+t

lemma spread_shift {k:ℕ} (x:Fin k→ℝ) (t:ℝ) : shift t x∈spread k ↔ x∈spread k := by
  simp [spread,shift,add_sub_add_right_eq_sub]

lemma base_shift {k:ℕ} (x:Fin k→ℝ) (t:ℝ) : base (shift t x)=base x := by
  by_cases hx:x∈spread k
  · simp [base,Set.indicator_of_mem hx,Set.indicator_of_mem ((spread_shift x t).mpr hx)]
  · have hnx:shift t x∉spread k:=fun H=>hx ((spread_shift x t).mp H)
    simp [base,Set.indicator_of_notMem hx,Set.indicator_of_notMem hnx]

end
end MFC


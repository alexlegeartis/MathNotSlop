import Ranks
import Distinct
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Set Filter Topology
namespace ZR
noncomputable section
variable {n : ℕ}
def missing (n : ℕ) (j : Fin 3) := {v : Fin n → Obs | ∀ i, (v i).1 ≠ j}
def bad (n : ℕ) := (missing n 0 ∪ missing n 1) ∪ missing n 2
lemma missing_ms (n : ℕ) (j : Fin 3) : MeasurableSet (missing n j) := by
  unfold missing
  rw [setOf_forall]
  exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).fst (measurableSet_singleton j).compl)
lemma bad_ms (n : ℕ) : MeasurableSet (bad n) :=
  ((missing_ms n 0).union (missing_ms n 1)).union (missing_ms n 2)
lemma missing_prob (n : ℕ) (j : Fin 3) : (iid typeLaw n).real (missing n j) = (2/3:ℝ)^n := by
  have h : MeasurePreserving Prod.fst typeLaw typeU := measurePreserving_fst
  change (iid typeLaw n).real {v | ∀ i, v i ∈ Prod.fst ⁻¹' ({j}ᶜ : Set (Fin 3))} = _
  rw [iid_all,mp_real h (measurableSet_singleton j).compl,
    probReal_compl_eq_one_sub (measurableSet_singleton j), typeMassReal]
  norm_num
lemma bad_limit : Tendsto (fun n => (iid typeLaw n).real (bad n)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  refine squeeze_zero (fun _ => measureReal_nonneg)
    (f:=fun n => (iid typeLaw n).real (bad n)) (g:=fun n => (2/3:ℝ)^n+(2/3:ℝ)^n+(2/3:ℝ)^n)
    ?_ (by simpa using (h.add h).add h)
  intro n
  unfold bad
  refine (measureReal_union_le _ _).trans ?_
  rw [missing_prob]
  exact add_le_add (by simpa only [missing_prob] using
    (measureReal_union_le (μ:=iid typeLaw n) (missing n 0) (missing n 1))) le_rfl
lemma nice (n : ℕ) : ∀ᵐ v ∂iid typeLaw n, (∀ i, (v i).2 ≤ 1/4) ∧
    Function.Injective (fun i => (v i).2) := by
  have mp : MeasurePreserving Prod.snd typeLaw radU := measurePreserving_snd
  have ht := (iid_map typeLaw radU mp n).quasiMeasurePreserving.ae (inj_ae realOrder radU n)
  have he (i : Fin n) : ∀ᵐ v ∂iid typeLaw n, (v i).2 ≤ 1/4 := by
    have h : MeasurePreserving (fun v : Fin n → Obs => v i) (iid typeLaw n) typeLaw :=
      measurePreserving_eval (fun _ : Fin n => typeLaw) i
    exact (h.quasiMeasurePreserving.ae typeLaw_ae).mono (fun _ hu => hu.2)
  exact (ae_all_iff.mpr he).and ht
lemma ranks_exist {v : Fin n → Obs} (hv : v ∉ bad n) (hi : Function.Injective (fun i => (v i).2)) :
    ∃ r : Fin 3 → ℝ, (∀ j, IsLeast (radii v j) (r j)) ∧ Function.Injective r := by
  have e (j : Fin 3) : ∃ i, (v i).1 = j := by
    by_contra! h
    apply hv
    fin_cases j
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have m (j : Fin 3) : ∃ r, IsLeast (radii v j) r := by
    have hf : (radii v j).Finite := (finite_range (fun i => (v i).2)).subset (by
      rintro r ⟨i,hi'⟩; exact ⟨i,by simp [hi']⟩)
    obtain ⟨i,he⟩ := e j
    exact hf.isCompact.exists_isLeast ⟨(v i).2,i,Prod.ext he rfl⟩
  choose r hr using m
  refine ⟨r,hr,?_⟩
  intro j k hjk
  obtain ⟨i,ei⟩ := (hr j).1
  obtain ⟨l,el⟩ := (hr k).1
  have hil : i=l := hi (by simp [ei,el,hjk])
  subst l
  exact congrArg Prod.fst (ei.symm.trans el)
end
end ZR

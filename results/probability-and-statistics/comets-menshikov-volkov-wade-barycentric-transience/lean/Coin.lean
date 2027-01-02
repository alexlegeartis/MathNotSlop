import Model
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal MeasureTheory ProbabilityTheory
namespace CMVW
noncomputable section
def ν : Measure (Fin 4) := (1/4:ℝ≥0∞) • Measure.count
lemma ν_singleton (i : Fin 4) : ν {i} = 1/4 := by simp [ν]
instance : IsProbabilityMeasure ν := by
  constructor
  unfold ν
  rw [Measure.smul_apply, ← Finset.coe_univ, Measure.count_apply_finset]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
def μ : Measure Ω := Measure.infinitePi (fun _ : ℕ => ν)
instance : IsProbabilityMeasure μ := by unfold μ; infer_instance
lemma eval_meas (n : ℕ) : Measurable (fun ω : Ω => ω n) := measurable_pi_apply n
lemma eval_law (n : ℕ) : μ.map (fun ω : Ω => ω n) = ν := by unfold μ; exact Measure.infinitePi_map_eval _ _
lemma eval_ind : iIndepFun (fun n (ω : Ω) => ω n) μ := by
  unfold μ
  exact iIndepFun_infinitePi (X := fun _ x => x) (fun _=>measurable_id)
def pref (n : ℕ) (ω : Ω) (i : (range n)) : Fin 4 := ω i.val
lemma pref_meas (n : ℕ) : Measurable (pref n) := measurable_pi_iff.mpr fun i => eval_meas _
def F : Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq n := MeasurableSpace.comap (pref n) inferInstance
  mono' n m h := by
    refine MeasurableSpace.comap_le_comap_of_eq_comp (fun a (i : (range n)) => a ⟨i.val, mem_range.mpr ((mem_range.mp i.property).trans_le h)⟩) ?_ rfl
    exact measurable_pi_iff.mpr fun i => measurable_pi_apply _
  le' n := (pref_meas n).comap_le
lemma pref_F (n : ℕ) : Measurable[F n] (pref n) := comap_measurable _
lemma eval_F {i n : ℕ} (h : i<n) : Measurable[F n] (fun ω : Ω => ω i) :=
  (measurable_pi_apply (⟨i,mem_range.mpr h⟩ : (range n))).comp (pref_F n)
lemma prefix_ind (n : ℕ) : Indep (MeasurableSpace.comap (fun ω:Ω=>ω n) inferInstance) (F n) μ := by
  have H := eval_ind.indepFun_finset (range n) {n}
    (Finset.disjoint_singleton_right.mpr notMem_range_self) eval_meas
  have J := H.comp measurable_id (measurable_pi_apply (⟨n,by simp⟩ : ({n}:Finset ℕ)))
  exact J.symm
lemma eval_atom (n : ℕ) (i : Fin 4) : μ {ω : Ω | ω n=i}=1/4 := by
  have H : {ω : Ω | ω n=i}=(fun ω : Ω=>ω n)⁻¹' ({i}:Set (Fin 4)) := by ext ω; simp
  rw [H,←Measure.map_apply (eval_meas n) (measurableSet_singleton i),eval_law,ν_singleton]
lemma step_meas {A : Type*} [MeasurableSpace A] {f : A→ℝ} {a : A→Fin 4}
    (hf : Measurable f) (ha : Measurable a) : Measurable (fun ω=>step (f ω) (a ω)) := by
  have ht : Measurable (fun ω : A => if f ω<K then (3:ℕ) else if K<f ω then 1 else 2) :=
    Measurable.ite (measurableSet_lt hf measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const hf) measurable_const measurable_const)
  have he : Measurable (fun ω : A => (a ω).val) := (measurable_of_finite Fin.val).comp ha
  unfold step
  exact Measurable.ite (measurableSet_lt he ht) measurable_const measurable_const
lemma next_meas {A : Type*} [MeasurableSpace A] {f d : A→ℝ}
    (hf : Measurable f) (hd : Measurable d) (n : ℕ) :
    Measurable (fun ω=>next n (f ω) (d ω)) := by unfold next; fun_prop
lemma Y_F (n : ℕ) : Measurable[F n] (fun ω=>Y ω n) := by
  induction n with
  | zero => simp only [Y_zero]; exact measurable_const
  | succ n ih =>
    have H := ih.mono (F.mono (Nat.le_succ n)) le_rfl
    have H' := eval_F (Nat.lt_succ_self n)
    simp only [Y_succ,delta]
    exact @next_meas Ω (F (n+1)) (fun ω => Y ω n) (fun ω => step (Y ω n) (ω n)) H (@step_meas Ω (F (n+1)) (fun ω => Y ω n) (fun ω => ω n) H H') (n+1)
lemma delta_F (n : ℕ) : Measurable[F (n+1)] (fun ω=>delta ω n) :=
  @step_meas Ω (F (n+1)) (fun ω => Y ω n) (fun ω => ω n) ((Y_F n).mono (F.mono (Nat.le_succ n)) le_rfl) (eval_F (Nat.lt_succ_self n))
lemma X_F (n : ℕ) : Measurable[F n] (fun ω=>X ω n) := by
  induction n with
  | zero => simp only [X_zero]; exact measurable_const
  | succ n ih =>
    simp only [X_succ]
    exact (ih.mono (F.mono (Nat.le_succ n)) le_rfl).add (delta_F n)
lemma G_F (n : ℕ) : Measurable[F n] (fun ω=>G ω n) := (X_F n).sub (Y_F n)
lemma Y_meas (n : ℕ) : Measurable (fun ω=>Y ω n) := (Y_F n).mono (F.le n) le_rfl
lemma X_meas (n : ℕ) : Measurable (fun ω=>X ω n) := (X_F n).mono (F.le n) le_rfl
lemma G_meas (n : ℕ) : Measurable (fun ω=>G ω n) := (G_F n).mono (F.le n) le_rfl
lemma delta_meas (n : ℕ) : Measurable (fun ω=>delta ω n) := (delta_F n).mono (F.le (n+1)) le_rfl
lemma integrable_bounded {f : Ω→ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ ω, |f ω|≤C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall (fun ω=>by simpa only [Real.norm_eq_abs] using h ω))
lemma X_int (n : ℕ) : Integrable (fun ω=>X ω n) μ := integrable_bounded (X_meas n) _ fun ω=>X_bound ω n
lemma Y_int (n : ℕ) : Integrable (fun ω=>Y ω n) μ := integrable_bounded (Y_meas n) _ fun ω=>Y_bound ω n
lemma G_int (n : ℕ) : Integrable (fun ω=>G ω n) μ := (X_int n).sub (Y_int n)
lemma delta_int (n : ℕ) : Integrable (fun ω=>delta ω n) μ := integrable_bounded (delta_meas n) _ fun ω=>(delta_abs ω n).le
end
end CMVW

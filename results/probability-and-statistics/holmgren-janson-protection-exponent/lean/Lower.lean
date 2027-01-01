import Mixing
open MeasureTheory Set Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace HJ
lemma all_born_protected {m} (hm : 0<m) (k : ℕ) {a : Sample m} {t : ℝ} (H : M hm k a≤t) :
    Protected a k t := by
  intro w hw hLeaf
  let i : Fin m := ⟨0,hm⟩
  let u := w++[i]++defaultWord hm (k-(w.length+1))
  have hu : u.length=k := by dsimp [u]; simp only [List.length_append,List.length_singleton,defaultWord_len]; omega
  have H' := M_ge hm k a hu
  have H'' : birth a (w++[i])≤birth a u := birth_mono_append a _ _
  exact (not_lt_of_ge ((H''.trans H').trans H)) (hLeaf.2 i)

lemma q_tail {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ]
    (facts : BirthFacts μ) (hm : 2≤m) (k : ℕ) {θ : ℝ} (hθ : 0<θ) (hθ1 : θ<1)
    (t : ℝ) :
    1-Real.exp (-(θ*(t-rate m θ*(k:ℝ))))≤q μ k t := by
  have hmpos : 0<m := by omega
  let S := {a : Sample m | t<M hmpos k a}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (M_meas hmpos k)
  have H1 : μ.real Sᶜ≤q μ k t := by
    apply measureReal_mono _ (measure_ne_top μ _)
    intro a ha
    apply all_born_protected hmpos k
    exact le_of_not_gt ha
  have H2 := measureReal_add_measureReal_compl (μ:=μ) hS
  have H3 := M_tail_rate facts hm k hθ hθ1 (t-rate m θ*(k:ℝ))
  have He : rate m θ*(k:ℝ)+(t-rate m θ*(k:ℝ))=t := by ring
  rw [He] at H3
  change μ.real S≤_ at H3
  simp at H2
  linarith

lemma int_exp_integrable {a : ℝ} (ha : 0<a) (s : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp ((-a)*t)) (Ici s) :=
  (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) s)
lemma int_exp {a : ℝ} (ha : 0<a) (s : ℝ) :
    (∫ t in Ici s, Real.exp ((-a)*t))=Real.exp ((-a)*s)/a := by
  rw [integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  ring
lemma lower_kernel {θ : ℝ} (hθ : 0<θ) (s : ℝ) :
    (∫ t in Ici s, expo t*(1-Real.exp (-(θ*(t-s))))) =
      θ/(1+θ)*Real.exp (-s) := by
  let g : ℝ→ℝ := fun t => Real.exp (θ*s)*Real.exp ((-(1+θ))*t)
  have hg : IntegrableOn g (Ici s) :=
    (int_exp_integrable (show 0<1+θ by positivity) s).const_mul _
  have HE : (fun t : ℝ => expo t*(1-Real.exp (-(θ*(t-s))))) = fun t => expo t-g t := by
    funext t
    unfold expo g
    rw [mul_sub,mul_one,←Real.exp_add,←Real.exp_add]
    congr 2
    ring
  rw [HE,integral_sub (expo_integrable s) hg,expo_mass]
  dsimp [g,expo]
  rw [integral_const_mul, int_exp (show 0<1+θ by positivity)]
  have H : Real.exp (θ*s)*Real.exp ((-(1+θ))*s)=Real.exp (-s) := by
    rw [←Real.exp_add]
    congr 1; ring
  rw [←mul_div_assoc,H]
  field_simp
  ring

theorem P_lower {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ]
    (facts : BirthFacts μ) (hm : 2≤m) (k : ℕ) {θ : ℝ} (hθ : 0<θ) (hθ1 : θ<1) :
    θ/(1+θ)*Real.exp (-(rate m θ*(k:ℝ)))≤P μ k := by
  let s:=rate m θ*(k:ℝ)
  have hs : 0≤s := mul_nonneg (rate_pos hm hθ hθ1).le (by positivity)
  have hInt := lap_integrable (q_meas μ k) (fun t ht => ⟨q_nonneg μ k t,q_le_one μ k t⟩)
  have hSub : Ici s⊆Ici (0:ℝ) := fun _ h => hs.trans h
  have hK : IntegrableOn (fun t => expo t*(1-Real.exp (-(θ*(t-s))))) (Ici s) := by
    apply (expo_integrable s).mono_nonneg (by unfold expo; fun_prop)
    · apply (ae_restrict_iff' measurableSet_Ici).2
      refine Eventually.of_forall fun t ht => ?_
      apply mul_nonneg (expo_nonneg t)
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le (sub_nonneg.mpr ht))))
    · apply (ae_restrict_iff' measurableSet_Ici).2
      refine Eventually.of_forall fun t ht => ?_
      simpa using mul_le_mul_of_nonneg_left (show 1-Real.exp (-(θ*(t-s)))≤1 by linarith [Real.exp_pos (-(θ*(t-s)))]) (expo_nonneg t)
  calc
    θ/(1+θ)*Real.exp (-s) = ∫ t in Ici s, expo t*(1-Real.exp (-(θ*(t-s)))) := (lower_kernel hθ s).symm
    _ ≤ ∫ t in Ici s, expo t*q μ k t := by
      apply setIntegral_mono_on hK (hInt.mono_set hSub) measurableSet_Ici
      intro t ht
      exact mul_le_mul_of_nonneg_left (q_tail facts hm k hθ hθ1 t) (expo_nonneg t)
    _ ≤ P μ k := by
      unfold P lap
      apply setIntegral_mono_set hInt
      apply (ae_restrict_iff' measurableSet_Ici).2
      · exact Eventually.of_forall fun t ht => mul_nonneg (expo_nonneg t) (q_nonneg μ k t)
      · exact Eventually.of_forall hSub
end HJ

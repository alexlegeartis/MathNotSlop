import GlobalMoments
import Continuity
import CountKernel
import Positive
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
namespace CompactChain
open MeasureTheory
open scoped ENNReal
noncomputable section

instance data_infinite : Infinite Data := Infinite.of_injective
  (fun l:ℕ => (⟨l,((0:Layer l),(0:Bit))⟩:Data)) (fun _ _ h=>congrArg Sigma.fst h)

def actualWeight (e:Data↪ℕ) (s:Space e) : ℝ := weight ((realizeEquiv e).symm s)
lemma actualWeight_nonneg (e:Data↪ℕ) (s:Space e) : 0≤actualWeight e s := weight_nonneg _
lemma pActual_nonneg (e:Data↪ℕ) (s t:Space e) : 0≤pActual e s t := p_nonneg _ _
lemma mass_actual (e:Data↪ℕ) : HasSum (actualWeight e) 1 := transfer_sum e weight 1 total_weight
lemma row_actual (e:Data↪ℕ) (s:Space e) : HasSum (fun t=>actualWeight e t*pActual e s t) 1 := by
  have h := (kernelIdentities.rowS ((realizeEquiv e).symm s)).hasSum
  rw [kernelIdentities.row] at h
  exact transfer_sum e _ 1 h
lemma col_actual (e:Data↪ℕ) (t:Space e) : HasSum (fun s=>actualWeight e s*pActual e s t) 1 := by
  have h := (kernelIdentities.colS ((realizeEquiv e).symm t)).hasSum
  rw [kernelIdentities.col] at h
  exact transfer_sum e _ 1 h
lemma two_actual (e:Data↪ℕ) (s t:Space e) : HasSum (fun z=>actualWeight e z*pActual e s z*pActual e z t) 1 := by
  have h := (kernelIdentities.twoS ((realizeEquiv e).symm s) ((realizeEquiv e).symm t)).hasSum
  rw [kernelIdentities.two] at h
  exact transfer_sum e _ 1 h

variable (e:Data↪ℕ)
local instance : MeasurableSpace (Space e) := borel (Space e)
local instance : BorelSpace (Space e) := ⟨rfl⟩
local instance : Countable (Space e) := space_countable e

def μ : Measure (Space e) := atoms (fun s=>ENNReal.ofReal (actualWeight e s))
def P : Space e→Measure (Space e) := transK (fun s=>ENNReal.ofReal (actualWeight e s)) (fun s t=>ENNReal.ofReal (pActual e s t))

theorem actual_kernel : IsProbabilityMeasure (μ e) ∧ Measurable (P e) ∧ (∀ s,IsProbabilityMeasure (P e s)) ∧
    (μ e).bind (P e)=μ e ∧ ∀ s,(P e s).bind (P e)=μ e := by
  apply realize
  · exact real_mass (mass_actual e) (actualWeight_nonneg e)
  · intro s
    have H:=real_mass (row_actual e s) (fun t=>mul_nonneg (actualWeight_nonneg e t) (pActual_nonneg e s t))
    exact H.congr_fun (fun t=>by rw [ENNReal.ofReal_mul (actualWeight_nonneg e t)])
  · intro t
    have H:=real_mass (col_actual e t) (fun s=>mul_nonneg (actualWeight_nonneg e s) (pActual_nonneg e s t))
    exact H.congr_fun (fun s=>by rw [ENNReal.ofReal_mul (actualWeight_nonneg e s)])
  · intro s t; exact real_pair (actualWeight_nonneg e) (pActual_nonneg e) s t (two_actual e s t)
lemma withDensity_P (s:Space e) : P e s = (μ e).withDensity (fun t=>ENNReal.ofReal (pActual e s t)) := by
  apply Measure.ext_of_singleton
  intro t
  rw [P,trans_atom,withDensity_apply _ (measurableSet_singleton t),lintegral_singleton,μ,atom,mul_comm]
lemma μ_full (O:Set (Space e)) (ho:IsOpen O) (hne:O.Nonempty) : 0<μ e O := by
  apply atoms_positive (fun (a:Color×Data)=>realizeEquiv e (a.1,some a.2)) (dense_live e)
  · rintro ⟨i,l,x⟩
    change 0<ENNReal.ofReal (weight ((realizeEquiv e).symm (realizeEquiv e (i,some ⟨l,x⟩))))
    rw [Equiv.symm_apply_apply,ENNReal.ofReal_pos];exact weight_pos i l x
  · exact ho
  · exact hne

lemma actual_same_color (s t:Space e) (h:dist s t<1) : pActual e s t=0 := by
  let x := (realizeEquiv e).symm s
  let y := (realizeEquiv e).symm t
  have hxy : x.1=y.1 := by
    by_contra hn
    have hs := color_sep e x y hn
    have hx : realizeEquiv e x=s := (realizeEquiv e).apply_symm_apply s
    have hy : realizeEquiv e y=t := (realizeEquiv e).apply_symm_apply t
    rw [hx,hy] at hs
    exact (not_le_of_gt h) hs
  change p x y=0
  rcases x with ⟨i,a⟩; rcases y with ⟨j,b⟩
  change i=j at hxy; subst j
  exact p_same_color _ _ _
lemma jump_bound (s:Space e) : P e s {t | 1≤dist s t}=1 := by
  letI : IsProbabilityMeasure (P e s) := (actual_kernel e).2.2.1 s
  let bad : Set (Space e) := {t|dist s t<1}
  have hb : MeasurableSet bad := (isOpen_lt (continuous_const.dist continuous_id) continuous_const).measurableSet
  have hz : P e s bad=0 := by
    rw [P,transK,atoms,Measure.sum_apply _ hb]
    apply ENNReal.tsum_eq_zero.2
    intro t;rw [Measure.smul_apply,Measure.dirac_apply' t hb]
    by_cases h:t∈bad
    · have hp := actual_same_color e s t h
      simp [hp]
    · simp [Set.indicator_of_notMem h]
  have hc : {t : Space e|1≤dist s t}=badᶜ := by ext t;simp [bad,not_lt]
  rw [hc,measure_compl hb (by rw [hz];simp),hz,measure_univ,tsub_zero]

/-- Actual compact metric, countable, full-support probability and continuous
transition density with stationarity, exact two-step mixing and universal
positive jump length. No mathematical input assumed. -/
theorem compact_markov_density : ∃ e:Data↪ℕ,
    CompactSpace (Space e) ∧ Countable (Space e) ∧
    IsProbabilityMeasure (μ e) ∧ Measurable (P e) ∧
    (∀ s, IsProbabilityMeasure (P e s)) ∧
    Continuous (fun z:Space e×Space e=>pActual e z.1 z.2) ∧
    (∀ s t,pActual e s t≥0) ∧
    (∀ s,P e s=(μ e).withDensity (fun t=>ENNReal.ofReal (pActual e s t))) ∧
    (∀ O:Set (Space e), IsOpen O→O.Nonempty→0<μ e O) ∧
    (μ e).bind (P e)=μ e ∧ (∀ s,(P e s).bind (P e)=μ e) ∧
    (∀ s,P e s {t|1≤dist s t}=1) := by
  obtain ⟨f,hf⟩ := exists_injective_nat Data
  let e : Data↪ℕ := ⟨f,hf⟩
  have H := actual_kernel e
  exact ⟨e,space_compact e,space_countable e,H.1,H.2.1,H.2.2.1,p_cont e,pActual_nonneg e,withDensity_P e,μ_full e,H.2.2.2.1,H.2.2.2.2,jump_bound e⟩
end
end CompactChain

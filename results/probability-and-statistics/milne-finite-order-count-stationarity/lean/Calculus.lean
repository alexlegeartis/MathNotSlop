import Witness
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Integral

namespace MFC
open scoped BigOperators ENNReal Matrix
open MeasureTheory Set Matrix
noncomputable section

/-- Bounded measurable nonnegative density with a finite diameter bound
    on the tuples carrying positive intensity. -/
def Controlled {k:ℕ} (d:(Fin k→ℝ)→ℝ) : Prop :=
  Measurable d ∧ ∃ C D:ℝ,0<C ∧ 0<D ∧
    (∀ x,0≤d x ∧ d x≤C) ∧ ∀ x,d x≠0→∀ i j,|x i-x j|≤D

lemma base_controlled (k:ℕ) : Controlled (@base k) := by
  refine ⟨base_meas k,1,(k+2:ℕ),by norm_num,by positivity,base_bound,?_⟩
  intro x H
  have Hs:x∈spread k:=by
    by_contra hb
    exact H (Set.indicator_of_notMem hb _)
  exact Hs

lemma pert_controlled (k:ℕ) : Controlled (@pert k) := by
  refine ⟨pert_meas k,3/2,(k+2:ℕ),by norm_num,by positivity,pert_bound,?_⟩
  intro x H
  have Hs:x∈spread k:=by
    by_contra hb
    exact H (pert_zero_outside hb)
  exact Hs

def intensity {k:ℕ} (d:(Fin k→ℝ)→ℝ) : Measure (Fin k→ℝ) :=
  volume.withDensity (fun x=>ENNReal.ofReal (d x))

def BoundedSets {q:ℕ} (A:Fin q→Set ℝ) : Prop :=
  ∃ R:ℝ,0≤R ∧ ∀ r,A r⊆Icc (-R) R

def touch {k q:ℕ} (A:Fin q→Set ℝ) : Set (Fin k→ℝ) :=
  {x|∃ j:Fin k,∃ r:Fin q,x j∈A r}

def cube {k:ℕ} (R:ℝ) : Set (Fin k→ℝ) := Icc (fun _=>-R) (fun _=>R)

lemma touch_meas {k q:ℕ} (A:Fin q→Set ℝ) (hA:∀r,MeasurableSet (A r)) :
    MeasurableSet (@touch k q A) := by
  unfold touch
  simp only [Set.setOf_exists]
  exact MeasurableSet.iUnion fun j=>MeasurableSet.iUnion fun r=>
    (hA r).preimage (measurable_pi_apply j)

lemma cube_meas {k:ℕ} (R:ℝ) : MeasurableSet (@cube k R) := measurableSet_Icc

lemma cube_finite {k:ℕ} (R:ℝ) : volume (@cube k R)≠∞ := by
  unfold cube
  rw [Real.volume_Icc_pi]
  exact ENNReal.prod_ne_top (fun _ _=>ENNReal.ofReal_ne_top)

lemma touch_cube {k q:ℕ} {d:(Fin k→ℝ)→ℝ} {D R:ℝ}
    (hd:∀ x,d x≠0→∀ i j,|x i-x j|≤D)
    {A:Fin q→Set ℝ} (hA:∀r,A r⊆Icc (-R) R) {x:Fin k→ℝ}
    (hx:x∈touch A) (hn:d x≠0) : x∈cube (R+D) := by
  obtain ⟨j,r,hjr⟩:=hx
  have hi:=hA r hjr
  simp only [mem_Icc] at hi
  change (∀ i,-(R+D)≤x i) ∧ (∀ i,x i≤R+D)
  constructor <;> intro i
  · have H':= (abs_le.mp (hd x hn i j)).1
    linarith [hi.1,H']
  · have H:=(abs_le.mp (hd x hn i j)).2
    linarith [hi.2,H]

lemma finite_touch {k q:ℕ} {d:(Fin k→ℝ)→ℝ} (hd:Controlled d)
    {A:Fin q→Set ℝ} (hA:∀ r,MeasurableSet (A r)) (hb:BoundedSets A) :
    intensity d (touch A)≠∞ := by
  obtain ⟨hm,C,D,hC,hD,hbound,hspread⟩:=hd
  obtain ⟨R,hR,hAR⟩:=hb
  rw [intensity,withDensity_apply _ (touch_meas A hA)]
  have LE:(∫⁻ x in touch A, ENNReal.ofReal (d x))≤
      ∫⁻ x, (cube (R+D)).indicator (fun _=>ENNReal.ofReal C) x ∂(volume:Measure (Fin k→ℝ)) := by
    rw [← lintegral_indicator (touch_meas A hA)]
    apply lintegral_mono
    intro x
    by_cases H:x∈touch A
    · rw [Set.indicator_of_mem H]
      by_cases Z:d x=0
      · simp [Z]
      · rw [Set.indicator_of_mem (touch_cube hspread hAR H Z)]
        exact ENNReal.ofReal_le_ofReal (hbound x).2
    · simp [Set.indicator_of_notMem H]
  apply ne_top_of_le_ne_top _ LE
  rw [lintegral_indicator (cube_meas _),lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cube_finite _)

def exponent {k:ℕ} (d:(Fin k→ℝ)→ℝ) (v:Fin k→ℝ→ℝ) : ℝ :=
  ∫ x:Fin k→ℝ, ((∏ j,v j (x j))-1)*d x

lemma test_one_outside {k m q:ℕ} (mark:Fin k→Fin m) (w:Fin k→ℕ)
    (A:Fin q→Set ℝ) (z:Fin m→Fin q→ℝ) {x:Fin k→ℝ}
    (hx:x∉touch A) : (∏ j,test mark w A z j (x j))=1 := by
  classical
  apply Finset.prod_eq_one
  intro j _
  unfold test
  apply Finset.prod_eq_one
  intro r _
  have H:x j∉A r:=fun H=>hx ⟨j,r,H⟩
  simp [H]

lemma exponent_integrable {k m q:ℕ} {d:(Fin k→ℝ)→ℝ} (hd:Controlled d)
    (mark:Fin k→Fin m) (w:Fin k→ℕ)
    (A:Fin q→Set ℝ) (hA:∀r,MeasurableSet (A r)) (hb:BoundedSets A)
    (z:Fin m→Fin q→ℝ) (hz:OpenCube z) :
    Integrable (fun x:Fin k→ℝ=>((∏ j,test mark w A z j (x j))-1)*d x) volume := by
  obtain ⟨hm,C,D,hC,hD,hbound,hspread⟩:=hd
  obtain ⟨R,hR,hAR⟩:=hb
  have hg:Integrable ((cube (R+D)).indicator (fun _ : Fin k→ℝ=>2*C)) volume:=by
    rw [integrable_indicator_iff (cube_meas _)]
    exact integrableOn_const (cube_finite _)
  have Hv:=test_good mark w A hA z hz
  apply hg.mono
  · exact (((Finset.measurable_fun_prod _ fun j _=>(Hv.1 j).comp (measurable_pi_apply j)).sub
      measurable_const).mul hm).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    by_cases hx:x∈cube (R+D)
    · rw [Set.indicator_of_mem hx,Real.norm_eq_abs,abs_mul,Real.norm_eq_abs,abs_of_nonneg (hbound x).1,
        abs_of_pos (by positivity : 0<2*C)]
      have Hprod: |∏ j,test mark w A z j (x j)|≤1:=by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one (fun _ _=>abs_nonneg _) (fun j _=>Hv.2 j (x j))
      have Hsub : abs ((∏ j,test mark w A z j (x j))-1) ≤ 2 := by
        have := abs_sub (∏ j,test mark w A z j (x j)) (1:ℝ)
        norm_num at this
        linarith
      exact mul_le_mul Hsub (hbound x).2 (hbound x).1 (by norm_num)
    · by_cases Z:d x=0
      · simp [Z,Set.indicator_of_notMem hx]
      · have ht:x∉touch A:=fun H=>hx (touch_cube hspread hAR H Z)
        rw [test_one_outside mark w A z ht]
        simp [Set.indicator_of_notMem hx]

lemma exponent_delta {k m q:ℕ} (hk:0<k) (mark:Fin k→Fin m) (w:Fin k→ℕ)
    (A:Fin q→Set ℝ) (hA:∀r,MeasurableSet (A r)) (hb:BoundedSets A)
    (z:Fin m→Fin q→ℝ) (hz:OpenCube z) :
    exponent pert (test mark w A z)=exponent base (test mark w A z)+
      eps k*(moment (test mark w A z)).det := by
  unfold exponent pert
  simp_rw [mul_add]
  have H:Integrable (fun x:Fin k→ℝ=>((∏ j,test mark w A z j (x j))-1)*(eps k*h x)) volume:=by
    have H':(fun x:Fin k→ℝ=>((∏ j,test mark w A z j (x j))-1)*(eps k*h x)) =
        fun x=>eps k*(h x*(∏ j,test mark w A z j (x j))-h x):=by
      funext x; ring
    rw [H']
    exact ((h_mul_prod_integrable _ (test_good mark w A hA z hz)).sub (h_integrable k)).const_mul _
  rw [integral_add (exponent_integrable (base_controlled k) mark w A hA hb z hz) H,
    int_signed_delta hk _ (test_good mark w A hA z hz)]

lemma bounded_shift {q:ℕ} {A:Fin q→Set ℝ} (hb:BoundedSets A) (t:ℝ) :
    BoundedSets (shifted A t):=by
  obtain ⟨R,hR,hA⟩:=hb
  refine ⟨R+|t|,by positivity,?_⟩
  intro r s hs
  have H:=hA r hs
  simp only [mem_Icc] at H ⊢
  constructor <;> linarith [neg_abs_le t,le_abs_self t]

lemma bounded_witness (p:ℕ) : BoundedSets (witnessSets p):=by
  refine ⟨(2^p+1:ℕ),by positivity,?_⟩
  intro r s hs
  have H:=witness_subset p r hs
  exact ⟨le_trans (by exact neg_nonpos.mpr (by positivity) : -((2^p+1:ℕ):ℝ)≤0) H.1,H.2.le⟩

lemma test_shift_eq {k m q:ℕ} (mark:Fin k→Fin m) (w:Fin k→ℕ)
    (A:Fin q→Set ℝ) (z:Fin m→Fin q→ℝ) (t s:ℝ) (j:Fin k) :
    test mark w (shifted A t) z j (s+t)=test mark w A z j s:=by
  classical
  unfold test shifted
  simp

lemma exponent_base_shift {k m q:ℕ} (mark:Fin k→Fin m) (w:Fin k→ℕ)
    (A:Fin q→Set ℝ) (z:Fin m→Fin q→ℝ) (t:ℝ) :
    exponent base (test mark w (shifted A t) z)=exponent base (test mark w A z) := by
  unfold exponent
  let f: (Fin k→ℝ)→ℝ:=fun x=>((∏ j,test mark w (shifted A t) z j (x j))-1)*base x
  change (∫ x,f x)=(∫ x:Fin k→ℝ,((∏ j,test mark w A z j (x j))-1)*base x)
  have E:(fun x=>f (x+(fun _:Fin k=>t))) =
      fun x:Fin k→ℝ=>((∏ j,test mark w A z j (x j))-1)*base x:=by
    funext x
    unfold f
    change ((∏ j,test mark w (shifted A t) z j (x j+t))-1)*base (shift t x)=_
    simp_rw [test_shift_eq,base_shift]
  rw [← E]
  exact (integral_add_right_eq_self (fun _:Fin k=>t) (f:=f)).symm

end
end MFC


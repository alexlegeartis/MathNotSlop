import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
open MeasureTheory Set
open scoped ENNReal
namespace Branch
variable {ι X : Type*}
lemma scalar (s : Finset ι) (u v : ι → ℝ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1) (hv : ∀ i, v i ≤ 1)
    (h : ∀ i, p*u i ≤ v i) :
    p*(1-∏ i ∈ s, (1-u i)) ≤ 1-∏ i ∈ s, (1-v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    let A := ∏ j ∈ s, (1-u j)
    have ha : 0 ≤ A := Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hu' j)
    have ha' : A ≤ 1 := Finset.prod_le_one (fun j _ => sub_nonneg.mpr (hu' j))
      (fun j _ => sub_le_self _ (hu j))
    have hk : 0 ≤ 1-p*(1-A) := sub_nonneg.mpr
      (mul_le_one₀ hp' (sub_nonneg.mpr ha') (sub_le_self _ ha))
    have hh := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hv i))
    have hj := mul_le_mul_of_nonneg_right (h i) hk
    have hl := mul_nonneg (mul_nonneg hp (hu i))
      (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr ha'))
    unfold A at hj hl
    linarith only [hh,hj,hl]

variable [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
def exceed (U : ι → Set X) (s : Finset ι) : Set (ι → X) := ⋃ i ∈ s, {x | x i ∈ U i}
lemma prob_exceed (U : ι → Set X) (h : ∀ i, MeasurableSet (U i)) (s : Finset ι) :
    (Measure.infinitePi (fun _ : ι => ν) (exceed U s)).toReal =
    1 - ∏ i ∈ s, (1-(ν (U i)).toReal) := by
  have e : exceed U s = (Set.pi (s : Set ι) (fun i => (U i)ᶜ))ᶜ := by
    ext x
    simp [exceed,Set.mem_pi]
  have hm : MeasurableSet (Set.pi (s : Set ι) (fun i => (U i)ᶜ)) :=
    MeasurableSet.pi s.countable_toSet fun i _ => (h i).compl
  rw [e,prob_compl_eq_one_sub hm,ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one,Measure.infinitePi_pi _ (fun i _ => (h i).compl),ENNReal.toReal_prod]
  simp_rw [prob_compl_eq_one_sub (h _), ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one]

lemma union_prob [Countable ι] (U V : ι → Set X) (hu : ∀ i, MeasurableSet (U i))
    (hv : ∀ i, MeasurableSet (V i)) {p : ℝ≥0∞} (hp : p ≤ 1) (h : ∀ i, p*ν (U i) ≤ ν (V i)) :
    p * Measure.infinitePi (fun _ : ι => ν) (⋃ i, {x : ι → X | x i ∈ U i}) ≤
    Measure.infinitePi (fun _ : ι => ν) (⋃ i, {x : ι → X | x i ∈ V i}) := by
  classical
  let μ := Measure.infinitePi (fun _ : ι => ν)
  have eq (W : ι → Set X) : μ (⋃ i, {x : ι → X | x i ∈ W i}) =
      ⨆ s : Finset ι, μ (exceed W s) := by
    have mono : Monotone (exceed W) := by
      intro s t hst x hx
      obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨i,hst hi,he⟩
    rw [← mono.measure_iUnion]
    congr 1
    ext x
    simp only [exceed,mem_iUnion,exists_prop,mem_setOf_eq]
    exact ⟨fun ⟨i,hi⟩ => ⟨{i},i,by simp,hi⟩,fun ⟨_,i,_,hi⟩ => ⟨i,hi⟩⟩
  rw [eq U, eq V, ENNReal.mul_iSup]
  apply iSup_le
  intro s
  refine le_iSup_of_le s ?_
  have pf := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top pf (measure_ne_top _ _))
    (measure_ne_top _ _)).mp
  unfold μ
  rw [ENNReal.toReal_mul,prob_exceed ν U hu,prob_exceed ν V hv]
  have b (A : Set X) : (ν A).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ:=ν) (s:=A))
  exact scalar s _ _ _ ENNReal.toReal_nonneg
    (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp)
    (fun _ => ENNReal.toReal_nonneg) (fun i => b (U i)) (fun i => b (V i))
    (fun i => by simpa only [ENNReal.toReal_mul] using ENNReal.toReal_mono (measure_ne_top _ _) (h i))
end Branch

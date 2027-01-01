import SineGauge
open MeasureTheory
namespace MS
theorem antipodal_mass {n : ℕ} {μ : Measure (U n)} (he : EvenMeasure μ) (x : U n) :
    μ {negUnit x} = μ {x} := by
  have pre : negUnit ⁻¹' ({negUnit x} : Set (U n)) = {x} := by
    ext y
    change negUnit y = negUnit x ↔ y = x
    constructor
    · intro h; simpa only [negUnit_neg] using congrArg negUnit h
    · exact congrArg negUnit
  calc
    μ {negUnit x} = (Measure.map negUnit μ) {negUnit x} := by rw [show Measure.map negUnit μ = μ from he]
    _ = μ {x} := by rw [Measure.map_apply (negUnit_continuous n).measurable (measurableSet_singleton _), pre]

theorem half_mass {n : ℕ} {μ : Measure (U n)} (he : EvenMeasure μ) (x : U n)
    (h : μ.real {x} + μ.real {negUnit x} = 1) : μ.real {x} = 1/2 := by
  unfold Measure.real at *
  rw [antipodal_mass he x] at h
  linarith
open scoped BigOperators ENNReal RealInnerProductSpace
open Set Finset
noncomputable section
variable {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n))

lemma axis_inj : Function.Injective (axisUnit b) := by
  intro i j h
  exact b.toBasis.injective (congrArg Subtype.val h)
lemma opposite_axis_ne (i j : Fin n) : axisUnit b i≠negUnit (axisUnit b j) := by
  intro h
  have he : b i= -b j := congrArg Subtype.val h
  have hz : inner ℝ (b i) (b i)= -inner ℝ (b i) (b j) := by
    calc
      _ = inner ℝ (b i) (-(b j)) := congrArg (inner ℝ (b i)) he
      _ = _ := inner_neg_right _ _
  have h1 := (orthonormal_iff_ite.mp b.orthonormal) i j
  rw [real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,h1] at hz
  split_ifs at hz <;> norm_num at hz

def linePair (i : Fin n) : Set (U n) := {axisUnit b i} ∪ {negUnit (axisUnit b i)}

lemma square_line (i j : Fin n) : (inner ℝ (b i) (b j))^2 = if i=j then 1 else 0 := by
  rw [(orthonormal_iff_ite.mp b.orthonormal) i j]
  split_ifs <;> norm_num
lemma axis_mem_line (i j : Fin n) : axisUnit b j∈linePair b i ↔ i=j := by
  simp only [linePair,Set.mem_union,Set.mem_singleton_iff]
  constructor
  · intro h; rcases h with h|h
    · exact (axis_inj b h).symm
    · exact False.elim (opposite_axis_ne b j i h)
  · intro h; subst j; exact Or.inl rfl
lemma neg_mem_line (i j : Fin n) : negUnit (axisUnit b j)∈linePair b i ↔ i=j := by
  simp only [linePair,Set.mem_union,Set.mem_singleton_iff]
  constructor
  · intro h; rcases h with h|h
    · exact False.elim (opposite_axis_ne b i j h.symm)
    · exact (axis_inj b (by simpa only [negUnit_neg] using congrArg negUnit h)).symm
  · intro h; subst j; exact Or.inr rfl

theorem axis_half {μ : Measure (U n)} [IsFiniteMeasure μ] (hi : IsoMeasure μ) (he : EvenMeasure μ)
    (hc : ∀ u∈μ.support,∃ i : Fin n,u=axisUnit b i ∨ u=negUnit (axisUnit b i)) (i : Fin n) :
    μ {axisUnit b i}=1/2 ∧ μ {negUnit (axisUnit b i)}=1/2 := by
  classical
  have h : (fun u : U n=>(inner ℝ (b i) (u:E n))^2)=ᵐ[μ] (linePair b i).indicator (fun _=> (1:ℝ)) := by
    filter_upwards [μ.support_mem_ae] with u hu
    obtain ⟨j,hj⟩ := hc u hu
    rcases hj with rfl|rfl
    · rw [indicator_apply,axis_mem_line]
      change (inner ℝ (b i) (b j))^2=_
      rw [square_line]; split_ifs <;> rfl
    · rw [indicator_apply,neg_mem_line]
      change (inner ℝ (b i) (-(b j)))^2=_
      rw [inner_neg_right,neg_sq,square_line]; split_ifs <;> rfl
  have H := hi (b i)
  have hm : MeasurableSet (linePair b i) := (measurableSet_singleton _).union (measurableSet_singleton _)
  rw [integral_congr_ae h,integral_indicator_const (1:ℝ) hm, smul_eq_mul,mul_one,b.norm_eq_one,one_pow] at H
  have hd : Disjoint ({axisUnit b i} : Set (U n)) {negUnit (axisUnit b i)} := Set.disjoint_singleton.mpr (opposite_axis_ne b i i)
  unfold linePair at H
  rw [measureReal_union hd (measurableSet_singleton _)] at H
  have hp := half_mass he (axisUnit b i) H
  have hp' : μ {axisUnit b i}=1/2 := by
    apply ENNReal.toReal_eq_toReal_iff' (by finiteness) (by norm_num) |>.mp
    simpa [Measure.real] using hp
  exact ⟨hp',(antipodal_mass he _).trans hp'⟩

def axes (b : OrthonormalBasis (Fin n) ℝ (E n)) : Finset (U n) :=
    (Finset.univ.image (axisUnit b)) ∪ (Finset.univ.image fun i=>negUnit (axisUnit b i))
lemma axes_mem (u : U n) : u∈axes b ↔ ∃ i : Fin n,u=axisUnit b i ∨ u=negUnit (axisUnit b i) := by
  classical
  simp only [axes,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨i,Or.inl rfl⟩
    · exact ⟨i,Or.inr rfl⟩
  · rintro ⟨i,h|h⟩
    · exact Or.inl ⟨i,h.symm⟩
    · exact Or.inr ⟨i,h.symm⟩
lemma neg_axis_inj : Function.Injective (fun i=>negUnit (axisUnit b i)) := by
  intro i j h
  apply axis_inj b
  simpa only [negUnit_neg] using congrArg negUnit h
lemma axes_disjoint : Disjoint (Finset.univ.image (axisUnit b)) (Finset.univ.image fun i=>negUnit (axisUnit b i)) := by
  rw [Finset.disjoint_left]
  intro u hu hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,hj⟩ := mem_image.mp hv
  exact opposite_axis_ne b i j hj.symm

/-- Literal half-Dirac cross measure. -/
def crossLaw : Measure (U n) := ∑ i,(1/2 : ENNReal) • (Measure.dirac (axisUnit b i)+Measure.dirac (negUnit (axisUnit b i)))
lemma crossLaw_axes : crossLaw b=∑ u∈axes b,(1/2 : ENNReal) • Measure.dirac u := by
  unfold crossLaw axes
  rw [sum_union (axes_disjoint b)]
  rw [sum_image (fun _ _ _ _ h=>axis_inj b h),sum_image (fun _ _ _ _ h=>neg_axis_inj b h)]
  simp_rw [smul_add,sum_add_distrib]

theorem cross_exact {μ : Measure (U n)} [IsFiniteMeasure μ] (hi : IsoMeasure μ) (he : EvenMeasure μ) :
    IsCross μ ↔ ∃ b : OrthonormalBasis (Fin n) ℝ (E n), μ=crossLaw b := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,?_⟩
    have H : ∀ᵐ u ∂μ,u∈axes b := by
      filter_upwards [μ.support_mem_ae] with u hu
      exact (axes_mem b u).mpr (hb u hu)
    rw [Measure.ae_mem_finset_iff] at H
    rw [crossLaw_axes]
    calc
      μ = ∑ u∈axes b, μ {u} • Measure.dirac u := H
      _ = _ := by
        apply sum_congr rfl; intro u hu
        obtain ⟨i,h|h⟩ := (axes_mem b u).mp hu
        · rw [h,(axis_half b hi he hb i).1]
        · rw [h,(axis_half b hi he hb i).2]
  · rintro ⟨b,rfl⟩
    refine ⟨b,?_⟩
    have H : ∀ᵐ u ∂crossLaw b,u∈axes b := by
      rw [crossLaw_axes,ae_finsetSum_measure_iff]
      intro u hu
      exact Measure.ae_smul_measure (by simpa using hu) _
    have hs : (crossLaw b).support⊆(axes b : Set (U n)) :=
      Measure.support_subset_of_isClosed (axes b).finite_toSet.isClosed H
    exact fun u hu=>(axes_mem b u).mp (hs hu)

lemma cross_integral (f : U n→ℝ) (hf : ∀ u,f (negUnit u)=f u) :
    (∫ u,f u ∂crossLaw b)=∑ i,f (axisUnit b i) := by
  unfold crossLaw
  have h (u : U n) : Integrable f (Measure.dirac u) := integrable_dirac (by simp)
  rw [integral_finsetSum_measure]
  · apply sum_congr rfl; intro i hi
    rw [integral_smul_measure,integral_add_measure (h _) (h _),integral_dirac,integral_dirac,hf]
    norm_num [smul_eq_mul,ENNReal.toReal_div]
    ring
  · intro i hi
    exact ((h _).add_measure (h _)).smul_measure (by norm_num)

lemma cross_actual_gauge (y : E n) : sineGauge (crossLaw b) y=basisGauge b y := by
  unfold sineGauge basisGauge
  rw [cross_integral b _ (fun u=>by change Real.sqrt (‖y‖^2-(inner ℝ y (-(u:E n)))^2)=_; rw [inner_neg_right,neg_sq])]
  rfl
end
end MS

import Examples
namespace RRRZ
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal Topology
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {d : ℕ} (μ : Measure (Vec d)) [IsProbabilityMeasure μ]
/-- Exact scale-local criterion for both original vector sample extremes. -/
theorem vector_leader_criterion :
    PositiveLower (leader μ) ↔ PositiveSmall (lawM μ (@up d)) :=
  original_criterion μ (@up d) up_meas vec_eq_meas (fun _=>le_rfl) (fun _ _=>le_antisymm)
theorem vector_antileader_criterion :
    PositiveLower (antileader μ) ↔ PositiveSmall (lawM μ (@down d)) :=
  original_criterion μ (@down d) down_meas vec_eq_meas (fun _=>le_rfl) (fun _ _ h1 h2=>le_antisymm h2 h1)
theorem vector_joint_criterion :
    PositiveLower (extremes μ) ↔
      PositiveSmall (lawM μ (@up d)) ∧ PositiveSmall (lawM μ (@down d)) := by
  rw [←vector_leader_criterion μ,←vector_antileader_criterion μ]
  constructor
  · rintro ⟨ε,hε,N,hN⟩
    exact ⟨⟨ε,hε,N,fun n hn=>(hN n hn).trans (measureReal_mono inter_subset_right)⟩,
      ⟨ε,hε,N,fun n hn=>(hN n hn).trans (measureReal_mono inter_subset_left)⟩⟩
  · rintro ⟨h1,h2⟩; exact vector_extremes μ h1 h2

lemma atomless_formula {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (m : Measure α) [IsProbabilityMeasure m] [NullSingletonClass m]
    (R : α→α→Prop) (hR : MeasurableSet (relSet R)) {t : ℝ} (ht:0<t) :
    lawM m R t = m.real {x | fail m R x≤t}/t := by
  unfold lawM
  have E : (fun x => if fail m R x≤t then 1/(t+atom m x) else 0) =
      ({x | fail m R x≤t}:Set α).indicator (fun _=>(1/t:ℝ)) := by
    funext x; by_cases h : fail m R x≤t <;> simp [h,atom,Measure.real]
  rw [E,integral_indicator_const (1/t) (measurableSet_le (fail_meas m R hR) measurable_const),smul_eq_mul]
  ring

/-- Literal Conjecture 1: the finite block may have dependent coordinates. -/
theorem conjecture1 (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hF : μ.support.Finite) (a : Vec d) (ha : a∈μ.support)
    (hmax : ∀ x∈μ.support,x≤a) :
    PositiveLower (fun n => (iid (μ.prod ν) n).real (win (prodRel (@up d) (fun x y : ℝ=>x≤y)) n)) := by
  have hae : ∀ᵐ x ∂μ,x∈μ.support := μ.support_mem_ae
  let U := (μ.support \ {a})ᶜ
  have hU : IsOpen U := (hF.sdiff.isClosed).isOpen_compl
  have haU : a∈U := by simp [U]
  have hpos : 0<μ U := (Measure.mem_support_iff_forall a).mp ha U (hU.mem_nhds haU)
  have he : U =ᵐ[μ] ({a}:Set (Vec d)) := by
    filter_upwards [hae] with x hx
    apply propext
    change (¬(x∈μ.support ∧ x∉({a}:Set (Vec d)))) ↔ x∈({a}:Set (Vec d))
    simp [hx]
  have hp : 0<μ.real {a} := ENNReal.toReal_pos (ne_of_gt (by rwa [← measure_congr he])) (measure_ne_top _ _)
  have hgreat : ∀ᵐ x ∂μ, up x a := hae.mono hmax
  refine ⟨μ.real {a},hp,1,?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  exact finite_block_suff μ ν (@up d) up_meas (fun x y : ℝ=>x≤y) scalar_le_meas scalar_has_max a hgreat k

lemma infinite_nat_no_endpoint (m : Measure ℝ) [IsProbabilityMeasure m]
    (hnat : m.support ⊆ Set.range (fun n : ℕ => (n:ℝ))) (hinf : m.support.Infinite) :
    ¬endpointAtom m := by
  rintro ⟨a,ha,hpa⟩
  have hAe : Iic a ∈ ae m := by
    have H := measure_add_measure_compl (μ:=m) (s:=Iic a) measurableSet_Iic
    rw [ha,measure_univ] at H
    exact mem_ae_iff.mpr ((ENNReal.add_right_inj (by norm_num : (1:ℝ≥0∞)≠∞)).mp (by simpa only [add_zero] using H))
  have hs : m.support ⊆ Iic a := Measure.support_subset_of_isClosed isClosed_Iic hAe
  have H : m.support ⊆ (fun k : ℕ => (k:ℝ)) '' {k : ℕ | k≤⌈a⌉₊} := by
    intro x hx
    obtain ⟨k,rfl⟩ := hnat hx
    refine ⟨k,?_,rfl⟩
    change k≤⌈a⌉₊
    have Hk : (k:ℝ)≤a := hs hx
    exact_mod_cast Hk.trans (Nat.le_ceil a)
  have finite : Set.Finite {k : ℕ | k≤⌈a⌉₊} := Set.finite_Iic _
  exact hinf ((finite.image _).subset H)

theorem conjecture2_nat (m v : Measure ℝ) [IsProbabilityMeasure m] [IsProbabilityMeasure v]
    (hm : m.support ⊆ Set.range (fun n : ℕ => (n:ℝ))) (hm' : m.support.Infinite)
    (hv : v.support ⊆ Set.range (fun n : ℕ => (n:ℝ))) (hv' : v.support.Infinite) :
    ¬PositiveLower (fun n => (iid (m.prod v) n).real (win (prodRel (fun x y : ℝ=>x≤y) (fun x y : ℝ=>x≤y)) n)) :=
  two_no_leader m v (infinite_nat_no_endpoint m hm hm') (infinite_nat_no_endpoint v hv hv')
end
end RRRZ
#print axioms RRRZ.vector_leader_criterion
#print axioms RRRZ.vector_antileader_criterion
#print axioms RRRZ.vector_joint_criterion
#print axioms RRRZ.atomless_formula
#print axioms RRRZ.conjecture1
#print axioms RRRZ.conjecture2_nat

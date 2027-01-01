import Radon
open MeasureTheory Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace RV
namespace RM
noncomputable section

variable {X Y A:Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [T2Space X] [WeaklyLocallyCompactSpace X] [SecondCountableTopology X] [SigmaCompactSpace X]
    [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    [T2Space Y] [WeaklyLocallyCompactSpace Y] [SecondCountableTopology Y] [SigmaCompactSpace Y]
    [MeasurableSpace A]

lemma compact_meas (n:ℕ) : MeasurableSet (compactCovering X n) :=
  (isCompact_compactCovering X n).isClosed.measurableSet

/-- Monotone-class proof for finite-measure product, analogous to the
mathlib FiniteMeasure.measurable_fun_prod lemma. -/
lemma finite_prod_meas {f:A→Measure X} {g:A→Measure Y}
    [∀ a,IsFiniteMeasure (f a)] [∀ a,IsFiniteMeasure (g a)]
    (hf:Measurable f) (hg:Measurable g) :
    Measurable (fun a=>(f a).prod (g a)) := by
  have H {u:Set X} {v:Set Y} (hu:MeasurableSet u) (hv:MeasurableSet v) :
      Measurable (fun a=>(f a) u * (g a) v) :=
    ((Measure.measurable_coe hu).comp hf).mul ((Measure.measurable_coe hv).comp hg)
  apply Measurable.measure_of_isPiSystem generateFrom_prod.symm isPiSystem_prod _
  · simp_rw [← Set.univ_prod_univ, Measure.prod_prod]
    exact H MeasurableSet.univ MeasurableSet.univ
  simp only [mem_image2,mem_ofPred_eq,forall_exists_index,and_imp]
  intro s u hu v hv he
  rw [← he]
  simp_rw [Measure.prod_prod]
  exact H hu hv

/-- Each locally finite product is determined by its increasing finite
compact restrictions; this also proves joint measurability. -/
lemma prod_meas : Measurable (fun p:RM X×RM Y => prod p.1 p.2) := by
  apply Measurable.subtype_mk
  let K (n:ℕ) := compactCovering X n ×ˢ compactCovering Y n
  have hK : ⋃ n,K n=univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩:=exists_mem_compactCovering x.1
    obtain ⟨m,hm⟩:=exists_mem_compactCovering x.2
    exact mem_iUnion.mpr ⟨max n m,compactCovering_subset X (le_max_left n m) hn,
      compactCovering_subset Y (le_max_right n m) hm⟩
  have hdir:Directed (· ⊆ ·) K :=
    fun n m => ⟨max n m,prod_mono (compactCovering_subset X (le_max_left n m))
      (compactCovering_subset Y (le_max_left n m)),prod_mono (compactCovering_subset X (le_max_right n m))
      (compactCovering_subset Y (le_max_right n m))⟩
  apply Measure.measurable_of_measurable_coe
  intro t ht
  have H: ∀ p:RM X×RM Y,(prod p.1 p.2:Measure (X×Y)) t =
      ⨆ n,((p.1:Measure X).restrict (compactCovering X n)).prod
        ((p.2:Measure Y).restrict (compactCovering Y n)) t := by
    intro p
    have H:=Measure.restrict_iUnion_apply_eq_iSup (μ:=(p.1:Measure X).prod (p.2:Measure Y)) hdir ht
    rw [hK,Measure.restrict_univ] at H
    simpa [K,Measure.prod_restrict] using H
  change Measurable (fun p:RM X×RM Y => (prod p.1 p.2:Measure (X×Y)) t)
  simp_rw [H]
  apply Measurable.iSup
  intro n
  let f (a:RM X×RM Y):Measure X := (a.1:Measure X).restrict (compactCovering X n)
  let g (a:RM X×RM Y):Measure Y := (a.2:Measure Y).restrict (compactCovering Y n)
  letI (a:RM X×RM Y):IsFiniteMeasure (f a) := isFiniteMeasure_restrict.mpr ((isCompact_compactCovering X n).measure_lt_top.ne)
  letI (a:RM X×RM Y):IsFiniteMeasure (g a) := isFiniteMeasure_restrict.mpr ((isCompact_compactCovering Y n).measure_lt_top.ne)
  have hf:Measurable f:= coe_meas.comp ((restrict_meas _ (compact_meas n)).comp measurable_fst)
  have hg:Measurable g:= coe_meas.comp ((restrict_meas _ (compact_meas n)).comp measurable_snd)
  exact (Measure.measurable_coe ht).comp (finite_prod_meas hf hg)

/-- The integral of an indicator of a measurable set in A×X against a
measurable family of finite measures on X is measurable in the parameter. -/
lemma finite_section_meas {f:A→Measure X} [∀ a,IsFiniteMeasure (f a)] (hf:Measurable f)
    {E:Set (A×X)} (hE:MeasurableSet E) :
    Measurable (fun a=>f a (Prod.mk a ⁻¹' E)) := by
  classical
  let g (a:A):Measure (A×X):=(f a).map (Prod.mk a)
  letI (a:A):IsFiniteMeasure (g a) := Measure.isFiniteMeasure_map _ _
  have Hg : Measurable g := by
    have Hr {u:Set A} {v:Set X} (hu:MeasurableSet u) (hv:MeasurableSet v) :
        Measurable (fun a=>g a (u ×ˢ v)) := by
      have He : ∀ a:A,g a (u ×ˢ v) = if a∈u then f a v else 0 := by
        intro a
        change ((f a).map (Prod.mk a)) (u ×ˢ v)=_
        rw [Measure.map_apply measurable_prodMk_left (hu.prod hv)]
        by_cases ha:a∈u
        · have hs : Prod.mk a ⁻¹' (u ×ˢ v)=v := by ext x; simp [ha]
          simp [ha,hs]
        · have hs : Prod.mk a ⁻¹' (u ×ˢ v)=∅ := by ext x; simp [ha]
          simp [ha,hs]
      simp_rw [He]
      exact ((Measure.measurable_coe hv).comp hf).piecewise hu measurable_const
    apply Measurable.measure_of_isPiSystem generateFrom_prod.symm isPiSystem_prod _
    · rw [← Set.univ_prod_univ]
      exact Hr MeasurableSet.univ MeasurableSet.univ
    simp only [mem_image2,mem_ofPred_eq,forall_exists_index,and_imp]
    intro s u hu v hv he
    rw [←he]
    exact Hr hu hv
  have H: ∀ a,g a E=f a (Prod.mk a ⁻¹' E):=fun a=>Measure.map_apply measurable_prodMk_left hE
  simp_rw [←H]
  exact (Measure.measurable_coe hE).comp Hg

lemma section_meas {f:A→RM X} (hf:Measurable f)
    {E:Set (A×X)} (hE:MeasurableSet E) :
    Measurable (fun a=>(f a:Measure X) (Prod.mk a ⁻¹' E)) := by
  have H: ∀ a,(f a:Measure X) (Prod.mk a ⁻¹' E)=
      ⨆ n,((f a:Measure X).restrict (compactCovering X n)) (Prod.mk a ⁻¹' E) := by
    intro a
    have hdir:Directed (·⊆·) (compactCovering X) := fun n m =>
      ⟨max n m,compactCovering_subset X (le_max_left n m),compactCovering_subset X (le_max_right n m)⟩
    have H:=Measure.restrict_iUnion_apply_eq_iSup (μ:=(f a:Measure X)) hdir
      (measurable_prodMk_left (x:=a) hE)
    rwa [iUnion_compactCovering X,Measure.restrict_univ] at H
  simp_rw [H]
  apply Measurable.iSup
  intro n
  let g (a:A):Measure X := (f a:Measure X).restrict (compactCovering X n)
  letI (a:A):IsFiniteMeasure (g a) := isFiniteMeasure_restrict.mpr ((isCompact_compactCovering X n).measure_lt_top.ne)
  have hg:Measurable g:=coe_meas.comp ((restrict_meas _ (compact_meas n)).comp hf)
  exact finite_section_meas hg hE

/-- Joint measurability of pushforward by a measurable family of
homeomorphisms, with arbitrary locally finite measures. -/
lemma joint_push_meas (e:A→(X≃ₜY)) (he:Measurable (fun p:A×X=>e p.1 p.2))
    (f:A→RM X) (hf:Measurable f) :
    Measurable (fun a=>push (e a) (f a)) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have H:∀ a,((push (e a) (f a):RM Y):Measure Y) s =
      (f a:Measure X) (Prod.mk a ⁻¹' ((fun p:A×X=>e p.1 p.2) ⁻¹' s)) := by
    intro a
    exact Measure.map_apply (e a).continuous.measurable hs
  change Measurable (fun a=>((push (e a) (f a):RM Y):Measure Y) s)
  simp_rw [H]
  exact section_meas hf (he hs)

end
end RM
end RV

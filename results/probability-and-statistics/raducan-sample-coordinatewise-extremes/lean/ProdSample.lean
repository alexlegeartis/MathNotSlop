import MarkSample
namespace RRRZ
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
def prodRel (R : α→α→Prop) (S : β→β→Prop) (x y : α×β) := R x.1 y.1 ∧ S x.2 y.2
def splitwin (R : α→α→Prop) (S : β→β→Prop) (n : ℕ) :
    Set ((Fin n → α) × (Fin n → β)) := {z | ∃ i, z.1∈tag R n i ∧ z.2∈tag S n i}
lemma splitwin_meas {R : α→α→Prop} {S : β→β→Prop} (hR : MeasurableSet (relSet R))
    (hS : MeasurableSet (relSet S)) (n : ℕ) : MeasurableSet (splitwin R S n) := by
  have E : splitwin R S n = ⋃ i, tag R n i ×ˢ tag S n i := by ext z; simp [splitwin]
  rw [E]
  exact MeasurableSet.iUnion (fun i => (tag_meas R hR n i).prod (tag_meas S hS n i))
lemma prodRel_meas {R : α→α→Prop} {S : β→β→Prop} (hR : MeasurableSet (relSet R))
    (hS : MeasurableSet (relSet S)) : MeasurableSet (relSet (prodRel R S)) := by
  exact (hR.preimage ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).inter
    (hS.preimage ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
lemma splitwin_real {R : α→α→Prop} {S : β→β→Prop} (hR : MeasurableSet (relSet R))
    (hS : MeasurableSet (relSet S)) (n : ℕ) :
    (iid (μ.prod ν) n).real (win (prodRel R S) n) =
      ((iid μ n).prod (iid ν n)).real (splitwin R S n) := by
  have mp := measurePreserving_arrowProdEquivProdArrow α β (Fin n) (fun _=>μ) (fun _=>ν)
  have he : (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)) ⁻¹' splitwin R S n =
      win (prodRel R S) n := by
    ext z
    change (∃ i : Fin n, (∀ j, j≠i→R (z j).1 (z i).1) ∧ (∀ j,j≠i→S (z j).2 (z i).2)) ↔ z∈win (prodRel R S) n
    simp [win,tag,prodRel,forall_and]
  have H := mp.measureReal_preimage (splitwin_meas hR hS n).nullMeasurableSet
  rw [he] at H
  exact H

lemma coord_ae {p : α → Prop} (h : ∀ᵐ x ∂μ,p x) (n : ℕ) :
    ∀ᵐ z ∂iid μ n,∀ i,p (z i) := by
  apply ae_all_iff.2
  intro i
  exact (measurePreserving_eval (fun _ : Fin n=>μ) i).quasiMeasurePreserving.ae h

/-- Adjoining a scalar to any correlated block with positive mass at a greatest value. -/
theorem finite_block_suff [MeasurableSingletonClass α] (R : α→α→Prop)
    (hR : MeasurableSet (relSet R)) (S : β→β→Prop)
    (hS : MeasurableSet (relSet S)) (hmax : ∀ n : ℕ, ∀ z : Fin (n+1)→β, ∃ i, z∈tag S (n+1) i)
    (a : α) (ha : ∀ᵐ x ∂μ, R x a) (n : ℕ) :
    μ.real {a} ≤ (iid (μ.prod ν) (n+1)).real (win (prodRel R S) (n+1)) := by
  rw [splitwin_real μ ν hR hS]
  let B := splitwin R S (n+1)
  have hB := splitwin_meas hR hS (n+1)
  have hs (y : Fin (n+1)→β) : μ {a} ≤ iid μ (n+1) ((fun x => (x,y)) ⁻¹' B) := by
    obtain ⟨i,hi⟩ := hmax n y
    have H : ∀ᵐ z ∂iid μ (n+1), z i=a → (z,y) ∈ B := by
      filter_upwards [coord_ae μ ha (n+1)] with z hz hza
      refine ⟨i,?_,hi⟩
      intro j _
      change R (z j) (z i)
      rw [hza]
      exact hz j
    have h := measure_mono_ae H
    have hh := (measurePreserving_eval (fun _ : Fin (n+1)=>μ) i).measure_preimage (measurableSet_singleton a).nullMeasurableSet
    exact (le_of_eq hh.symm).trans h
  have HH : μ {a} ≤ ((iid μ (n+1)).prod (iid ν (n+1))) B := by
    rw [Measure.prod_apply_symm hB]
    calc
      _ = ∫⁻ y : Fin (n+1)→β, μ {a} ∂iid ν (n+1) := by simp
      _ ≤ _ := lintegral_mono hs
  exact ENNReal.toReal_mono (measure_ne_top _ _) HH

lemma scalar_has_max (n : ℕ) (z : Fin (n+1) → ℝ) :
    ∃ i, z∈tag (fun x y : ℝ => x≤y) (n+1) i := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image z ⟨0,Finset.mem_univ _⟩
  exact ⟨i,fun j _ => hi j (Finset.mem_univ _)⟩
lemma scalar_le_meas : MeasurableSet (relSet (fun x y : ℝ => x≤y)) :=
  measurableSet_le measurable_fst measurable_snd

def endpointAtom (m : Measure ℝ) : Prop :=
  ∃ a : ℝ, m (Iic a)=1 ∧ 0<m.real {a}
def scalarCdf (m : Measure ℝ) (x : ℝ) := m.real (Iic x)
def exceed (m : Measure ℝ) (s : ℝ) := m.real (Ioi s)

lemma exceed_cdf (m : Measure ℝ) [IsProbabilityMeasure m] (s : ℝ) :
    scalarCdf m s=1-exceed m s := by
  have H := measureReal_add_measureReal_compl (μ:=m) (s:=Iic s) measurableSet_Iic
  rw [compl_Iic,probReal_univ] at H
  unfold scalarCdf exceed
  linarith

lemma two_upper (m v : Measure ℝ) [IsProbabilityMeasure m] [IsProbabilityMeasure v]
    (s : ℝ) (n : ℕ) :
    (iid (m.prod v) (n+1)).real (win (prodRel (fun x y : ℝ=>x≤y) (fun x y : ℝ=>x≤y)) (n+1)) ≤
      (1-exceed m s)^(n+1) + ((n+1:ℕ):ℝ)*exceed m s*(∫ y, (scalarCdf v y)^n ∂v) := by
  rw [splitwin_real m v scalar_le_meas scalar_le_meas]
  let A : Set (Fin (n+1)→ℝ) := Set.pi univ (fun _ => Iic s)
  let Bi := fun i : Fin (n+1) => {z : Fin (n+1)→ℝ | s<z i} ×ˢ tag (fun x y : ℝ=>x≤y) (n+1) i
  have E : splitwin (fun x y : ℝ=>x≤y) (fun x y : ℝ=>x≤y) (n+1) ⊆
      (A ×ˢ univ) ∪ ⋃ i, Bi i := by
    intro z hz
    obtain ⟨i,hx,hy⟩ := hz
    by_cases h : z.1∈A
    · exact Or.inl ⟨h,mem_univ _⟩
    · have hnot : s<z.1 i := by
        by_contra hb
        apply h
        intro j hj
        by_cases he : j=i
        · simpa [he] using le_of_not_gt hb
        · exact (hx j he).trans (le_of_not_gt hb)
      exact Or.inr (mem_iUnion.mpr ⟨i,hnot,hy⟩)
  have H := (measureReal_mono (μ:=(iid m (n+1)).prod (iid v (n+1))) E).trans (measureReal_union_le _ _)
  have hA : (iid m (n+1)).real A = (1-exceed m s)^(n+1) := by
    unfold A iid Measure.real
    rw [Measure.pi_pi]
    simp [ENNReal.toReal_pow,← exceed_cdf m s,scalarCdf,Measure.real]
  have hBi (i : Fin (n+1)) :
    ((iid m (n+1)).prod (iid v (n+1))).real (Bi i) =
      exceed m s*(∫ y, (scalarCdf v y)^n ∂v) := by
    unfold Bi
    rw [measureReal_prod_prod]
    have he := (measurePreserving_eval (fun _ : Fin (n+1)=>m) i).measureReal_preimage (s:=Ioi s) measurableSet_Ioi.nullMeasurableSet
    change (iid m (n+1)).real {z | s<z i} = exceed m s at he
    rw [he, tag_real v _ scalar_le_meas n i]
    rfl
  have HH := measureReal_iUnion_fintype_le (μ:=(iid m (n+1)).prod (iid v (n+1))) Bi
  simp_rw [hBi] at HH
  simp at HH
  rw [measureReal_prod_prod,hA,probReal_univ,mul_one] at H
  push_cast
  nlinarith
end
end RRRZ
#print axioms RRRZ.finite_block_suff
#print axioms RRRZ.two_upper

import Base
open MeasureTheory Set Filter
open scoped ENNReal
namespace ZR
noncomputable section
variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
lemma mp_real {μ : Measure X} {ν : Measure Y} {f : X→Y} (hf : MeasurePreserving f μ ν)
    {S : Set Y} (hs : MeasurableSet S) : μ.real (f ⁻¹' S)=ν.real S := by
  unfold Measure.real
  rw [← Measure.map_apply hf.measurable hs,hf.map_eq]
lemma mp_prod {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} {σ : Measure W}
    [SFinite μ] [SFinite ρ] {f : X→Y} {g : Z→W}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ρ σ) :
    MeasurePreserving (Prod.map f g) (μ.prod ρ) (ν.prod σ) where
  measurable := hf.measurable.prodMap hg.measurable
  map_eq := by rw [←Measure.map_prod_map μ ρ hf.measurable hg.measurable,hf.map_eq,hg.map_eq]
def split1 {n : ℕ} (i : Fin (n+1)) (v : Fin (n+1) → X) : X × (Fin n→X) :=
  (v i,fun j=>v (i.succAbove j))
def split2 {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) (v : Fin (n+2)→X) :
    (X×X) × (Fin n→X) := ((v i,v (i.succAbove j)),fun k=>v (i.succAbove (j.succAbove k)))
lemma split1_mp (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (split1 i) (iid μ (n+1)) (μ.prod (iid μ n)) :=
  measurePreserving_piFinSuccAbove (fun _=>μ) i
lemma split2_mp (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    MeasurePreserving (split2 i j) (iid μ (n+2)) ((μ.prod μ).prod (iid μ n)) := by
  have H := (measurePreserving_prodAssoc μ μ (iid μ n)).symm (MeasurableEquiv.prodAssoc : (X×X)×(Fin n→X) ≃ᵐ X×X×(Fin n→X))
  exact H.comp ((mp_prod (MeasurePreserving.id μ) (split1_mp μ j)).comp (split1_mp μ i))
lemma pair_mp (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} {i j : Fin (n+2)} (h : i≠j) :
    MeasurePreserving (fun v : Fin (n+2)→X => (v i,v j)) (iid μ (n+2)) (μ.prod μ) := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h.symm
  exact measurePreserving_fst.comp (split2_mp μ i k)
lemma iid_all (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) (S : Set X) :
    (iid μ n).real {v | ∀ i, v i∈S}=(μ.real S)^n := by
  rw [show {v : Fin n→X | ∀ i,v i∈S}=Set.univ.pi (fun _ : Fin n=>S) by ext; simp]
  simp [iid,Measure.real,Measure.pi_pi,ENNReal.toReal_pow]
lemma fiber_real {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure ν] {S : Set (X×Y)}
    (hs : MeasurableSet S) : (μ.prod ν).real S = ∫ x, ν.real ((Prod.mk x)⁻¹' S) ∂μ := by
  unfold Measure.real
  rw [Measure.prod_apply hs,integral_toReal (measurable_measure_prodMk_left hs).aemeasurable]
  exact Filter.Eventually.of_forall fun x=>measure_lt_top ν _
lemma iid_perm_mp (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun v : Fin n→X => v ∘ σ) (iid μ n) (iid μ n) := by
  have E : (fun v : Fin n→X => v ∘ σ) = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n=>X) σ.symm) := by
    funext v i
    simpa [Function.comp_apply] using (MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β:=fun _=>X) v (σ i)).symm
  rw [E]
  exact measurePreserving_piCongrLeft (fun _=>μ) σ.symm
lemma iid_map (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X→Y} (hf : MeasurePreserving f μ ν) (n : ℕ) :
    MeasurePreserving (fun v : Fin n→X=>fun i=>f (v i)) (iid μ n) (iid ν n) :=
  measurePreserving_pi (fun _=>μ) (fun _=>ν) (fun _=>hf)
end
end ZR

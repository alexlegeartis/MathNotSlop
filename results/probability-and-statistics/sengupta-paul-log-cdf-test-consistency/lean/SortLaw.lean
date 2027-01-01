import Arrival
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SP
noncomputable section

def U : Measure ℝ := volume.restrict (Ioo 0 1)
instance : IsProbabilityMeasure U := ⟨by simp [U, Real.volume_Ioo]⟩
lemma U_ae : ∀ᵐ u ∂U, u ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
def iid (P : Measure ℝ) (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => P)
instance (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) : IsProbabilityMeasure (iid P n) := by
  unfold iid; infer_instance

def sorted {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := v ∘ Tuple.sort v
lemma sorted_mono {n : ℕ} (v : Fin n → ℝ) : Monotone (sorted v) := Tuple.monotone_sort v
lemma cell_meas {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {v : Fin n → ℝ | σ = Tuple.sort v} := by
  have H : {v : Fin n → ℝ | σ = Tuple.sort v} =
    {v | Monotone (v ∘ σ)} ∩ {v | ∀ i j : Fin n, i < j → v (σ i)=v (σ j) → σ i < σ j} := by
      ext v; exact Tuple.eq_sort_iff
  rw [H]
  apply MeasurableSet.inter
  · have H' : {v : Fin n → ℝ | Monotone (v ∘ σ)} =
        ⋂ i : Fin n, ⋂ j : Fin n, if i ≤ j then {v | v (σ i)≤v (σ j)} else univ := by
      ext v
      simp only [mem_setOf_eq, mem_iInter, Monotone, Function.comp_apply]
      constructor
      · intro h i j; split <;> first | exact h ‹i ≤ j› | exact Set.mem_univ _
      · intro h i j hij; simpa [hij] using h i j
    rw [H']
    apply MeasurableSet.iInter; intro i
    apply MeasurableSet.iInter; intro j
    split
    · exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    · exact MeasurableSet.univ
  · have H' : {v : Fin n → ℝ | ∀ i j : Fin n, i < j → v (σ i)=v (σ j) → σ i < σ j} =
        ⋂ i : Fin n, ⋂ j : Fin n, if i < j ∧ ¬σ i < σ j then {v | v (σ i)≠v (σ j)} else univ := by
      ext v
      simp only [mem_setOf_eq,mem_iInter]
      constructor
      · intro h i j; split
        · exact fun E => ‹i < j ∧ ¬σ i < σ j›.2 (h i j ‹i < j ∧ ¬σ i < σ j›.1 E)
        · trivial
      · intro h i j hij E
        by_contra H
        exact (by simpa [hij,H] using h i j : v (σ i) ≠ v (σ j)) E
    rw [H']
    apply MeasurableSet.iInter; intro i
    apply MeasurableSet.iInter; intro j
    split
    · exact (measurableSet_eq_fun (f := fun v : Fin n → ℝ => v (σ i)) (g := fun v : Fin n → ℝ => v (σ j)) (measurable_pi_apply _) (measurable_pi_apply _)).compl
    · exact MeasurableSet.univ

lemma sorted_meas (n : ℕ) : Measurable (sorted (n := n)) := by
  intro s hs
  have h : sorted ⁻¹' s =
      ⋃ σ : Equiv.Perm (Fin n), {v | σ = Tuple.sort v} ∩ (fun v : Fin n → ℝ => v ∘ σ) ⁻¹' s := by
    ext v
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
    constructor
    · intro h; exact ⟨Tuple.sort v,rfl,h⟩
    · rintro ⟨σ,rfl,h⟩; exact h
  rw [h]
  exact MeasurableSet.iUnion fun σ => (cell_meas σ).inter
    ((measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)) hs)

lemma sorted_comp {n : ℕ} (q : ℝ → ℝ) (hq : MonotoneOn q (Ioo 0 1))
    (v : Fin n → ℝ) (hv : ∀ i, v i∈Ioo (0:ℝ) 1) :
    sorted (fun i => q (v i)) = fun i => q (sorted v i) := by
  symm
  exact (Tuple.comp_sort_eq_comp_iff_monotone (f := fun i : Fin n => q (v i)) (σ := Tuple.sort v)).2
    (fun ⦃i j⦄ hij => hq (hv (Tuple.sort v i)) (hv (Tuple.sort v j)) (sorted_mono v hij))

def orderLaw (P : Measure ℝ) (n : ℕ) : Measure (Fin n → ℝ) := (iid P n).map sorted
instance (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (orderLaw P n) := by
  unfold orderLaw
  exact Measure.isProbabilityMeasure_map (sorted_meas n).aemeasurable

def uv (n : ℕ) (ω : Ω) (i : Fin n) : ℝ := uni ω n (i.val+1)
lemma uv_meas (n : ℕ) : Measurable (uv n) :=
  measurable_pi_iff.mpr fun i => uni_meas n (i.val+1)

-- Classical normalized-exponential representation: DasGupta, Ch.6, Theorem 6.6(d).
def SpacingInput : Prop := ∀ n : ℕ, μ.map (uv n) = orderLaw U n

lemma iid_U_ae (n : ℕ) : ∀ᵐ v ∂iid U n, ∀ i, v i ∈ Ioo (0:ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => U) i).quasiMeasurePreserving.ae U_ae
lemma sorted_transform (q : ℝ → ℝ) (hm : Measurable q) (hq : MonotoneOn q (Ioo 0 1))
    (P : Measure ℝ) [IsProbabilityMeasure P] (hp : U.map q = P) (n : ℕ) :
    (orderLaw U n).map (fun v i => q (v i)) = orderLaw P n := by
  have H : (iid U n).map (fun v i => q (v i)) = iid P n := by
    unfold iid
    letI : ∀ i : Fin n, SigmaFinite (U.map q) := fun _ => hp ▸ inferInstance
    rw [Measure.pi_map_pi (fun i : Fin n => hm.aemeasurable)]
    simp_rw [hp]
  have hm' : Measurable (fun (v : Fin n→ℝ) (i : Fin n) => q (v i)) :=
    measurable_pi_iff.mpr fun i => hm.comp (measurable_pi_apply i)
  unfold orderLaw
  rw [Measure.map_map hm' (sorted_meas n), ← H, Measure.map_map (sorted_meas n) hm']
  apply Measure.map_congr
  filter_upwards [iid_U_ae n] with v hv
  exact (sorted_comp q hq v hv).symm

lemma sampleLaw (h : SpacingInput) (q : ℝ → ℝ) (hm : Measurable q) (hq : MonotoneOn q (Ioo 0 1))
    (P : Measure ℝ) [IsProbabilityMeasure P] (hp : U.map q = P) (n : ℕ) :
    μ.map (fun ω i => q (uv n ω i)) = orderLaw P n := by
  have H : Measurable (fun (v : Fin n→ℝ) (i : Fin n) => q (v i)) :=
    measurable_pi_iff.mpr fun i => hm.comp (measurable_pi_apply i)
  calc μ.map (fun ω i => q (uv n ω i)) = (μ.map (uv n)).map (fun v i => q (v i)) :=
      (Measure.map_map H (uv_meas n)).symm
    _ = _ := by rw [h n, sorted_transform q hm hq P hp n]
end
end SP

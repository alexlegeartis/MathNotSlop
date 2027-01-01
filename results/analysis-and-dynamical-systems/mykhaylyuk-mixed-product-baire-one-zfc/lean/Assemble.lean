import Graphs
open Set Filter Topology
namespace Mykh
noncomputable section
variable {ι : Type*} [LinearOrder ι]
abbrev Words (ι : Type*) [LinearOrder ι] := (d : ℕ) → (β : ι) → (Fin d → Iic β) → ℝ
def letters {d : ℕ} (β : ι) (v : Fin d → Iic β) : Finset ι :=
  insert β (Finset.univ.image (fun j => (v j).val))
def glue (c : Finset ι → Words ι) : Words ι :=
  fun d β v => c (letters β v) d β v
def Supported (c : Finset ι → Words ι) :=
  ∀ A d β v, letters β v ≠ A → c A d β v = 0
lemma glue_eq (c : Finset ι → Words ι) (hc : Supported c) (d : ℕ) (a : E ι) :
    HPoly d (glue c d) a = ∑ A ∈ (support a).powerset, HPoly d (c A d) a := by
  unfold HPoly
  rw [Finset.sum_comm (s := (support a).powerset)]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm (s := (support a).powerset)]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  have hm : letters β v ∈ (support a).powerset := by
    apply Finset.mem_powerset.mpr
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hβ
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact (tuples_mem _ _ _ _).mp hv j
  rw [Finset.sum_eq_single_of_mem (letters β v) hm]
  · rfl
  · intro A _ hA
    rw [hc A d β v hA.symm,zero_mul]
lemma glue_truncate (c : Finset ι → Words ι) (hc : Supported c)
    (degree : Finset ι → ℕ) (hd : ∀ A d, degree A ≤ d → ∀ β v, c A d β v = 0)
    (a : E ι) (D : ℕ) (hD : ∀ A ∈ (support a).powerset, degree A ≤ D) :
    (∑ d ∈ Finset.range D, HPoly d (glue c d) a) =
      ∑ A ∈ (support a).powerset, ∑ d ∈ Finset.range (degree A), HPoly d (c A d) a := by
  simp_rw [glue_eq c hc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A ha => ?_
  symm
  refine Finset.sum_subset (Finset.range_mono (hD A ha)) ?_
  intro d _ h
  have he := hd A d (Nat.le_of_not_gt (fun hlt => h (Finset.mem_range.mpr hlt)))
  simp [HPoly,he]
end
end Mykh

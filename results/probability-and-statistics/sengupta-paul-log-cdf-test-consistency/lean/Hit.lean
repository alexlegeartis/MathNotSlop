import Arrival
open MeasureTheory Set
namespace SP
lemma hit_cancel {A A' P : Set Ω} (hA : MeasurableSet A) (he : μ A' = μ A)
    (hsub : A ⊆ A') (hp : 0 < μ P) (hd : Disjoint P A)
    (hind : μ (P ∩ A') = μ P * μ A') : μ A = 0 := by
  have hzero : μ (A' \ A) = 0 := by
    rw [measure_sdiff hsub hA.nullMeasurableSet (measure_ne_top _ _), he, tsub_self]
  have hz : μ (P ∩ A') = 0 := measure_mono_null
    (show P ∩ A' ⊆ A' \ A from fun _ h => ⟨h.2, fun ha => Set.disjoint_left.mp hd h.1 ha⟩) hzero
  rw [hind,he] at hz
  exact (mul_eq_zero.mp hz).resolve_left hp.ne'
end SP

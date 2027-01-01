import Geometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
open Set MeasureTheory Metric
open scoped ENNReal
namespace Baratchart
noncomputable section

lemma hyperplane_null {n : ℕ} (i : Fin n) (c : ℝ) :
    volume {x : E n | x i=c}=0 := by
  let T : Set (Fin n→ℝ) := {y|y i=c}
  have hm : MeasurableSet T := (isClosed_eq (continuous_apply i) continuous_const).measurableSet
  have H := Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i c
  change volume T = 0 at H
  have he := (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hm.nullMeasurableSet
  change volume {x : E n | x i=c}=volume T at he
  rw [he]
  exact H
lemma disk_null {n : ℕ} (hn : 2≤n) (c r : ℝ) : volume (disk n c r)=0 := by
  let i : Fin n := ⟨0,by omega⟩
  exact measure_mono_null (fun x hx=>hx.1 i rfl) (hyperplane_null i c)
lemma singleton_null {n : ℕ} (hn : 2≤n) (x : E n) : volume ({x}:Set (E n))=0 := by
  let i : Fin n := ⟨0,by omega⟩
  apply measure_mono_null (t := {y : E n | y i = x i}) _ (hyperplane_null i (x i))
  intro y hy
  have he : y=x := hy
  subst y
  rfl
lemma finite_null {n : ℕ} (hn : 2≤n) (F : Finset (E n)) : volume (↑F : Set (E n))=0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert x F hx ih =>
    rw [Finset.coe_insert,Set.insert_eq]
    exact measure_union_null (singleton_null hn x) ih

lemma disk_union_null {n : ℕ} (hn : 2 ≤ n) (c r : ℝ) (F : Finset (E n)) :
    volume (disk n c r ∪ (↑F : Set (E n))) = 0 :=
  measure_union_null (disk_null hn c r) (finite_null hn F)

end
end Baratchart

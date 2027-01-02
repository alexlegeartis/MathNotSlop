import Answers
open Set
namespace Edmonds
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
def MetricCenter (C : (I→V)→V) : Prop :=
  ContinuousOn C (Domain I V) ∧
  (∀ v, AffineIndependent ℝ v → C v ∈ affineSpan ℝ (range v)) ∧
  (∀ v, AffineIndependent ℝ v → ∀ e : Equiv.Perm I,C (v∘e)=C v) ∧
  (∀ v, AffineIndependent ℝ v → ∀ f : V→V, Isometry f → C (f∘v)=f (C v))
def MetricFixed (v : I→V) (p : V) : Prop :=
  ∀ f : V→V, Isometry f → (∃ e : Equiv.Perm I, ∀ i, f (v i)=v (e i)) → f p=p
lemma agree_tuple (v : I→V) (p : V) {f : V→V} (hf : Isometry f) :
    ∃ E : V ≃ᵃⁱ[ℝ] V, E ∘ v = f ∘ v ∧ E p = f p := by
  let u : Option I → V := fun i => i.elim p v
  obtain ⟨E,h⟩ := extendDistances u (f ∘ u) (fun i j => hf.dist_eq _ _)
  exact ⟨E,funext fun i => h (some i),h none⟩
lemma metric_center_iff {C : (I→V)→V} : MetricCenter C ↔ IsoCenter C := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,h.2.2.1,fun v hv E => h.2.2.2 v hv E E.isometry⟩
  intro h
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro v hv f hf
  obtain ⟨E,he,hp⟩ := agree_tuple v (C v) hf
  rw [←he,h.2.2.2 v hv E,hp]
lemma metric_fixed_iff {v : I→V} {p : V} : MetricFixed v p ↔ Fixed v p := by
  constructor
  · exact fun h E => h E E.isometry
  rintro h f hf ⟨e,he⟩
  obtain ⟨E,ha,hp⟩ := agree_tuple v p hf
  exact hp.symm.trans (h E ⟨e,fun i => (congrFun ha i).trans (he i)⟩)
theorem metric_v1 {v : I→V} (hv : AffineIndependent ℝ v) :
    (∀ C : (I→V)→V,MetricCenter C → C v=bary v) ↔ Equifacetal v := by
  simp only [metric_center_iff]
  exact version1 hv
theorem metric_v2 :
    ∃ C : Option (Test I)→(I→V)→V,
      (∀ a,MetricCenter (C a)) ∧ ∀ v,AffineIndependent ℝ v →
        (Equifacetal v ↔ ∀ a,C a v=C none v) := by
  obtain ⟨C,h,hv⟩ := version2 (I:=I) (V:=V)
  exact ⟨C,fun a => metric_center_iff.mpr (center_iso (h a)),hv⟩
theorem metric_characterization {v : I→V} (hv : AffineIndependent ℝ v) {p : V} :
    (∃ C : (I→V)→V, MetricCenter C ∧ C v=p) ↔
      p∈affineSpan ℝ (range v) ∧ MetricFixed v p := by
  rw [metric_fixed_iff]
  constructor
  · rintro ⟨C,h,rfl⟩
    exact iso_fixed (metric_center_iff.mp h) hv
  intro H
  obtain ⟨C,h,e⟩ := (fixed_point_characterization hv).mpr H
  exact ⟨C,metric_center_iff.mpr (center_iso h),e⟩
end
end Edmonds

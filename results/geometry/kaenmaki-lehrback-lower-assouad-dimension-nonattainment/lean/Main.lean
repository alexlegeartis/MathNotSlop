import Companion
namespace LowerAssouad
open Set MeasureTheory
noncomputable section

theorem exact_euclidean_image :
    Set.range (fun x : Ray => code x.val)=F := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact code_mem_F y
  · intro hx
    let xx : F := ⟨x,hx⟩
    exact ⟨decode xx,congrArg Subtype.val (encode_decode xx)⟩

theorem ray_ball_eq_cyl (x : Ray) (k : ℕ) {R : ℝ} (hR : scale k≤R) (hR' : R<5*scale k) :
    Metric.closedBall x R=rayCyl (pref x.val k) := by
  ext y
  simp only [Metric.mem_closedBall,rayCyl,Set.mem_setOf_eq,prefix_length]
  exact ball_prefix x y k hR hR'

def pullMeasure (ν : Measure F) : Measure Ray := ν.map decode

instance (ν : Measure F) [IsFiniteMeasure ν] : IsFiniteMeasure (pullMeasure ν) :=
  ν.isFiniteMeasure_map decode

theorem push_pull (ν : Measure F) : pushMeasure (pullMeasure ν)=ν := by
  unfold pushMeasure pullMeasure
  rw [Measure.map_map encode_lip.continuous.measurable decode_lip.continuous.measurable]
  have he : encode ∘ decode=id := funext encode_decode
  rw [he,Measure.map_id]

theorem pull_push (μ : Measure Ray) : pullMeasure (pushMeasure μ)=μ := by
  unfold pushMeasure pullMeasure
  rw [Measure.map_map decode_lip.continuous.measurable encode_lip.continuous.measurable]
  have he : decode ∘ encode=id := funext decode_encode
  rw [he,Measure.map_id]

theorem pull_support (ν : Measure F) [IsFiniteMeasure ν] (hs : FullSupport ν) :
    rayFullSupport (pullMeasure ν) := by
  apply push_support_ray
  rw [push_pull]
  exact hs

theorem pull_regDim (ν : Measure F) [IsFiniteMeasure ν] :
    rayRegDim (pullMeasure ν)=regDim ν := by
  rw [regDim_transfer,push_pull]

/-- The exact source ultrametric example, including both dimensions and
the strict measure-dependent gap for every finite fully-supported measure. -/
theorem ultrametric_result :
    CompleteSpace Ray ∧ CompactSpace Ray ∧
    Metric.diam (univ : Set Ray)=1 ∧
    (∀ x : Ray, ∀ R>0, ∃ S : Finset Ray, rayCovers x R (R/2) S ∧ S.card≤3) ∧
    (∀ x : Ray, ∀ R>0, R<1 → ∃ y : Ray, R/5<dist x y ∧ dist x y≤R) ∧
    rayLowerDim=sDim ∧ rayUpperDim=sDim ∧
    (∀ (μ : Measure Ray) [IsFiniteMeasure μ], rayFullSupport μ → rayRegDim μ<rayLowerDim) :=
  ⟨ray_complete,inferInstance,ray_diam,ray_doubling,ray_annulus,
    rayLowerDim_eq,rayUpperDim_eq,ray_regDim_lt_lower⟩

/-- Exact main theorem stated in the pinned note, including d=1 and all
finite positive fully-supported Borel measures, not just doubling measures. -/
theorem original_euclidean_question :
    F.Nonempty ∧ F⊆Icc (0:ℝ) 1 ∧ IsCompact F ∧ Perfect F ∧
    lowerDim=Real.log 3/Real.log 5 ∧ upperDim=Real.log 3/Real.log 5 ∧
    (∀ (μ : Measure F) [IsFiniteMeasure μ], FullSupport μ → regDim μ<Real.log 3/Real.log 5) :=
  euclidean_result

/-- Original Käenmäki--Lehrbäck 2016 question also follows directly from
the Euclidean realization with its actual metric. -/
theorem original_metric_question :
    IsComplete F ∧ finitelyDoubling ∧ uniformlyPerfect ∧ lowerDim=sDim ∧
    (∀ (μ : Measure F) [IsFiniteMeasure μ], FullSupport μ → regDim μ<lowerDim) :=
  metric_result

#print axioms original_euclidean_question
#print axioms original_metric_question
#print axioms ultrametric_result
#print axioms exact_euclidean_image
#print axioms ray_ball_eq_cyl
#print axioms pull_regDim
#print axioms component_explicit_count
#print axioms ray_product_closed_embedding
#print axioms ray_exact_cover
#print axioms Ray_reg_cutoff
#print axioms F_reg_cutoff
#print axioms regAt_ratio_iff
#print axioms variational_consequence
end
end LowerAssouad

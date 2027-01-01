import Coordinates
open Set Metric MeasureTheory WithLp
open scoped ENNReal symmDiff RealInnerProductSpace
namespace Steiner
noncomputable section

instance bodyMeasurableSpace (d : ℕ) : MeasurableSpace (Body d) := borel (Body d)
instance bodyBorelSpace (d : ℕ) : BorelSpace (Body d) := ⟨rfl⟩

def fibers {d : ℕ} (hd : 0<d) (u : Sphere d) (K : Body d) (z : Cross d) : Set ℝ :=
  {t | coord hd u (z,t) ∈ car K}

/-- Classical Steiner symmetrization CD Def.1/Eq.1/Lem.1, with the
joint continuity on full-dimensional bodies in Klain (2012) p343.
The actual fibers (including empty/singleton) specify the map uniquely. -/
structure SteinerOp {d : ℕ} (hd : 0<d) (R : ℝ) where
  map : Sphere d × State d R → State d R
  continuous : Continuous map
  centered : ∀ (u : Sphere d) (K : State d R) (z : Cross d),
    (fibers hd u K.val z = ∅ ∧ fibers hd u (map (u,K)).val z = ∅) ∨
    ∃ (l m : ℝ), 0≤l ∧ fibers hd u K.val z = segment l m ∧
      fibers hd u (map (u,K)).val z = segment l 0

def sectionSet {d : ℕ} (hd : 0<d) (u : Sphere d) (A : Set (E d)) (z : Cross d) : Set ℝ :=
  {t | coord hd u (z,t) ∈ A}

lemma fibers_reflect {d : ℕ} (hd : 0<d) (u : Sphere d) (K : Body d) (z : Cross d) :
    fibers hd u (reflectBody u K) z = (fun t : ℝ => -t) ⁻¹' fibers hd u K z := by
  ext t
  change coord hd u (z,t) ∈ car (reflectBody u K) ↔ coord hd u (z,-t) ∈ car K
  rw [reflect_car,← coord_reflect]
  constructor
  · rintro ⟨x,hx,he⟩
    rwa [← he,reflect_inv]
  · intro hx
    exact ⟨reflect u (coord hd u (z,t)),hx,reflect_inv u _⟩

lemma section_symmDiff {d : ℕ} (hd : 0<d) (u : Sphere d) (K L : Body d) (z : Cross d) :
    sectionSet hd u (car K ∆ car L) z = fibers hd u K z ∆ fibers hd u L z := by
  ext t; simp [sectionSet,fibers,Set.symmDiff_def]

lemma section_car {d : ℕ} (hd : 0<d) (u : Sphere d) (K : Body d) (z : Cross d) :
    sectionSet hd u (car K) z = fibers hd u K z := rfl

lemma segment_reflect (l m : ℝ) : (fun t : ℝ => -t) ⁻¹' segment l m = segment l (-m) := by
  ext t
  simp only [mem_preimage,segment,mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

def fiberGap {d : ℕ} (hd : 0<d) (u : Sphere d) (K : Body d) (z : Cross d) : ℝ :=
  volume.real (fibers hd u K z ∆ fibers hd u (reflectBody u K) z)
def fiberMoment {d : ℕ} (hd : 0<d) (u : Sphere d) (K : Body d) (z : Cross d) : ℝ :=
  ∫ t in fibers hd u K z, weight (coord hd u (z,t)) ∂volume
def fiberLoss {d : ℕ} {R : ℝ} (hd : 0<d) (S : SteinerOp hd R) (u : Sphere d) (K : State d R) (z : Cross d) : ℝ :=
  fiberMoment hd u K.val z - fiberMoment hd u (S.map (u,K)).val z

lemma fiberMoment_eq {d : ℕ} (hd : 0<d) (u : Sphere d) (K : Body d) (z : Cross d) :
    fiberMoment hd u K z = ∫ t in fibers hd u K z, (‖z‖^2+t^2) ∂volume := by
  unfold fiberMoment
  simp_rw [coord_sq]

lemma fiber_pointwise {d : ℕ} {R : ℝ} (hd : 0<d) (S : SteinerOp hd R) (u : Sphere d) (K : State d R) (z : Cross d) :
    0≤fiberLoss hd S u K z ∧ (fiberGap hd u K.val z)^3≤32*fiberLoss hd S u K z := by
  unfold fiberLoss fiberGap
  rw [fiberMoment_eq,fiberMoment_eq,fibers_reflect]
  rcases S.centered u K z with ⟨he,hf⟩|⟨l,m,hl,he,hf⟩
  · rw [he,hf]; simp
  · rw [he,hf,segment_reflect]
    exact fiber_scalar hl m (‖z‖^2)

lemma fibers_empty_outside {d} {R : ℝ} (hd : 0<d) (u : Sphere d) (K : State d R)
    {z : Cross d} (hR : 0≤R) (hz : z ∉ closedBall 0 R) : fibers hd u K.val z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  have hn := norm_bound K.property ht
  have hsq := coord_sq hd u z t
  have hh : ¬ ‖z‖ ≤ R := by simpa [mem_closedBall,dist_zero_right] using hz
  unfold weight at hsq
  nlinarith [norm_nonneg (coord hd u (z,t)),norm_nonneg z]

lemma fiberGap_outside {d} {R : ℝ} (hd : 0<d) (u : Sphere d) (K : State d R)
    {z : Cross d} (hR : 0≤R) (hz : z ∉ closedBall 0 R) : fiberGap hd u K.val z=0 := by
  unfold fiberGap
  rw [fibers_reflect,fibers_empty_outside hd u K hR hz]
  simp
lemma fiberLoss_outside {d} {R : ℝ} (hd : 0<d) (S : SteinerOp hd R) (u : Sphere d) (K : State d R)
    {z : Cross d} (hR : 0≤R) (hz : z ∉ closedBall 0 R) : fiberLoss hd S u K z=0 := by
  unfold fiberLoss fiberMoment
  rw [fibers_empty_outside hd u K hR hz,fibers_empty_outside hd u (S.map (u,K)) hR hz]
  simp

end
end Steiner

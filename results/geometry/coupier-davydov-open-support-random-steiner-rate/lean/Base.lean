import ConvexBodyLocal
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

open Set Metric MeasureTheory
open scoped RealInnerProductSpace Pointwise ENNReal symmDiff
namespace Steiner
noncomputable section

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Sphere (d : ℕ) := {u : E d // ‖u‖ = 1}
abbrev Body (d : ℕ) := ConvexBody (E d)
def car {d : ℕ} (K : Body d) : Set (E d) := K.carrier
def ballBody (d : ℕ) (r : ℝ) (hr : 0 ≤ r) : Body d :=
  ⟨closedBall 0 r, convex_closedBall 0 r, isCompact_closedBall _ _, ⟨0, by simpa⟩⟩
def B (d : ℕ) : Body d := ballBody d 1 (by norm_num)
def vol {d : ℕ} (S : Set (E d)) : ℝ := volume.real S
def κ (d : ℕ) : ℝ := vol (car (B d))
def Good {d : ℕ} (R : ℝ) (K : Body d) : Prop :=
  car K ⊆ closedBall 0 R ∧ vol (car K) = κ d ∧ (interior (car K)).Nonempty
abbrev State (d : ℕ) (R : ℝ) := {K : Body d // Good R K}
def inertia {d : ℕ} (K : Body d) : ℝ := ∫ x in car K, ‖x‖^2 ∂volume
def deficit {d : ℕ} (K : Body d) : ℝ := inertia K - inertia (B d)
def gap {d : ℕ} (K L : Body d) : ℝ := vol (car K ∆ car L)

lemma car_ball {d : ℕ} (r : ℝ) (hr : 0 ≤ r) : car (ballBody d r hr) = closedBall 0 r := rfl
lemma car_B (d : ℕ) : car (B d) = closedBall 0 1 := rfl
lemma κ_pos (d : ℕ) : 0 < κ d := by
  unfold κ vol
  rw [car_B]
  exact ENNReal.toReal_pos (measure_closedBall_pos volume 0 zero_lt_one).ne' (isCompact_closedBall (0:E d) 1).measure_lt_top.ne

lemma finite_car {d} (K : Body d) : volume (car K) ≠ ∞ := K.isCompact.measure_lt_top.ne
lemma measurable_car {d} (K : Body d) : MeasurableSet (car K) := K.isClosed.measurableSet
lemma finite_subset {d} {K : Body d} {S : Set (E d)} (h : S ⊆ car K) : volume S ≠ ∞ :=
  ne_top_of_le_ne_top (finite_car K) (measure_mono h)

lemma κ_B_good {d} {R : ℝ} (hR : 1 ≤ R) : Good R (B d) := by
  refine ⟨by rw [car_B]; exact closedBall_subset_closedBall hR, rfl, ?_⟩
  rw [car_B]
  exact ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩

lemma norm_bound {d} {R : ℝ} {K : Body d} (h : Good R K) {x : E d} (hx : x ∈ car K) :
    ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using h.1 hx

def reflect {d : ℕ} (u : Sphere d) : E d ≃ₗᵢ[ℝ] E d :=
  (ℝ ∙ (u:E d))ᗮ.reflection
lemma reflect_formula {d} (u : Sphere d) (x : E d) :
    reflect u x = x - (2 * ⟪(u:E d),x⟫) • (u:E d) := by
  unfold reflect
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [u.property]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num
lemma reflect_inv {d} (u : Sphere d) (x : E d) :
    reflect u (reflect u x) = x := Submodule.reflection_reflection _ _
def reflectBody {d} (u : Sphere d) (K : Body d) : Body d :=
  ⟨reflect u '' car K, K.convex.linear_image (reflect u).toLinearEquiv.toLinearMap,
    K.isCompact.image (reflect u).continuous, K.nonempty.image _⟩
lemma reflect_car {d} (u : Sphere d) (K : Body d) :
    car (reflectBody u K) = reflect u '' car K := rfl
lemma reflect_good {d} {R : ℝ} (u : Sphere d) {K : Body d} (hK : Good R K) :
    Good R (reflectBody u K) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reflect_car]
    rintro y ⟨x,hx,rfl⟩
    simpa [mem_closedBall, dist_zero_right] using norm_bound hK hx
  · rw [reflect_car, vol, ← hK.2.1, vol]
    apply congrArg ENNReal.toReal
    have he := (reflect u).measurePreserving.measure_preimage
      ((reflect u).toHomeomorph.measurableEmbedding.measurableSet_image.mpr (measurable_car K)).nullMeasurableSet
    change volume ((reflect u) ⁻¹' ((reflect u) '' car K)) = volume ((reflect u) '' car K) at he
    rw [Set.preimage_image_eq _ (reflect u).injective] at he
    exact he.symm
  · rw [reflect_car]
    change (interior ((reflect u).toHomeomorph '' (car K))).Nonempty
    rw [← (reflect u).toHomeomorph.image_interior]
    exact hK.2.2.image _

lemma measure_homothety {d} (K : Body d) (a : E d) {t : ℝ} (ht : 0 ≤ t) :
    vol ((fun y : E d => a+t•y) '' car K) = t^d * vol (car K) := by
  have he : (fun y : E d => a+t•y) '' car K = (a+·) '' (t • car K) := by
    ext z; simp only [mem_image, mem_smul_set]; aesop
  rw [he, vol, Measure.real, image_add_left, measure_preimage_add, Measure.addHaar_smul_of_nonneg volume ht,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht _)]
  rw [finrank_euclideanSpace_fin]
  rfl

lemma dist_le_two_R {d} {K L : Body d} {R : ℝ} (hR : 1 ≤ R) (hK : Good R K) (hL : Good R L) :
    dist K L ≤ 2*R := by
  change hausdorffDist (car K) (car L) ≤ 2*R
  apply hausdorffDist_le_of_mem_dist (by linarith)
  · intro x hx
    obtain ⟨y,hy⟩ := L.nonempty
    refine ⟨y,hy,?_⟩
    calc
      dist x y ≤ ‖x‖+‖y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2*R := by linarith [norm_bound hK hx, norm_bound hL hy]
  · intro x hx
    obtain ⟨y,hy⟩ := K.nonempty
    refine ⟨y,hy,?_⟩
    calc
      dist x y ≤ ‖x‖+‖y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2*R := by linarith [norm_bound hL hx, norm_bound hK hy]

end
end Steiner

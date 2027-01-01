import ScaleOpt
import Hull
import MaskRigidity
import Distinct
import Adjacent
import Closest
import Segment
namespace Hoehner
open MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {N : ℕ} [NeZero N]
variable (H : HaarData E)
local instance : IsProbabilityMeasure H.ρ := H.probR
local instance : IsProbabilityMeasure H.σ := H.probS

lemma unit_optimal_tuple (hd : 3≤Module.finrank ℝ E) :
    ∃ a : Fin N → U E, Function.Injective (aVec a) ∧
      polyMean H.σ (aVec a)=optimum H.σ (unitBall : Body E) N := by
  obtain ⟨b,hb,hbo⟩ := opt_exists H.σ (unitBall : Body E) N
  obtain ⟨u,hu,_,_⟩ := common_orth hd (0:E) 0
  have hb' (i : Fin N) : ‖b i‖≤1 := by
    have hh := hb i
    change dist (b i) (0:E) ≤ 1 at hh
    rwa [dist_zero_right] at hh
  obtain ⟨a,ha,hao⟩ := push_sphere H.σ b hb' (asUnit u hu)
  have hfeas : a∈feasible (unitBall : Body E) N := by
    intro i
    change dist (a i) (0:E)≤1
    rw [dist_zero_right,ha]
  have hopt : polyMean H.σ a=optimum H.σ (unitBall : Body E) N := by
    exact le_antisymm (opt_bound H _ a hfeas) (hbo ▸ hao)
  have hin : Function.Injective a := sphere_distinct H.σ hd H.fullS a ha (fun y hy => by
    rw [hopt]
    exact opt_bound H _ y (by intro i; change dist (y i) (0:E)≤1; rw [dist_zero_right,hy]))
  let A : Fin N → U E := fun i => asUnit (a i) (ha i)
  exact ⟨A,hin,hopt⟩

/-- The higher-dimensional relative mean-width result, including every
N≥3, for actual compact convex bodies of nonempty interior. The only
external inputs are the classical Haar and measurable maximum facts. -/
theorem unique_ball (S : SelectionInput E) (hd : 3≤Module.finrank ℝ E) (hn : 3≤N) (K : Body E) :
    optimum H.σ K N / mean H.σ K ≥ optimum H.σ (unitBall : Body E) N ∧
      (optimum H.σ K N / mean H.σ K = optimum H.σ (unitBall : Body E) N ↔
        ∃ c : E, ∃ r : ℝ, 0<r ∧ K.carrier=closedBall c r) := by
  obtain ⟨a,hin,ha⟩ := unit_optimal_tuple H (N:=N) hd
  obtain ⟨X⟩ := S K
  obtain ⟨C,hC,hCb⟩ := body_bound K
  have hb (u:U E) : ‖X.x u‖≤C := hCb _ (X.mem u)
  have hmax (b : Fin N→E) (h : b ∈ feasible K N) : polyMean H.σ b≤optimum H.σ K N := opt_bound H K b h
  have hbound := mean_bound H K X hb a hmax
  rw [ha] at hbound
  refine ⟨(le_div_iff₀ (mean_pos H K)).mpr (by rwa [mul_comm]),?_⟩
  constructor
  · intro he
    have heq : mean H.σ K*polyMean H.σ (aVec a)=optimum H.σ K N := by
      rw [ha,mul_comm]
      exact ((div_eq_iff (mean_pos H K).ne').mp he).symm
    obtain ⟨i,j,hij,hd0,hd1,hmaxpair⟩ := closest_pair (aVec a) hn (fun i => unit_norm (a i)) hin
    have heqR := equal_fixed H K X hb a hmax heq
    have hp : pairAE H X.x (a i) (a j) := by
      filter_upwards [heqR] with R hR
      exact closest_chord (aVec a) (bVec X.x a R) (fun i => unit_norm (a i)) hin hij hd1 hmaxpair
        (fun k u hu => strict_equal H.σ H.fullS hR hu)
    obtain ⟨r,t,hrt⟩ := affine_closed (fun u : U E => support K u) hd
      (fun ε he => mask_approx H hd K X hC hb (support_lip K hCb) hd0 hd1 hp ε he)
    obtain ⟨hr,hr'⟩ := affine_ball H K r t hrt
    exact ⟨t,r,hr,hr'⟩
  · rintro ⟨c,r,hr,hK⟩
    apply (div_eq_iff (mean_pos H K).ne').mpr
    rw [mul_comm]
    exact ball_equality H K c r hr hK

#print axioms Hoehner.unique_ball
#print axioms Hoehner.two_vertices
#print axioms Hoehner.optimum_two
#print axioms Hoehner.constant_width_iff
#print axioms Hoehner.poly_two
#print axioms Hoehner.hull_support
#print axioms Hoehner.feasible_hull
#print axioms Hoehner.unit_optimal_tuple
#print axioms Hoehner.mean_bound
#print axioms Hoehner.equal_fixed
#print axioms Hoehner.closest_chord
#print axioms Hoehner.mask_approx
#print axioms Hoehner.affine_closed
#print axioms Hoehner.affine_ball
end
end Hoehner

import Support
import AverageMean
namespace Hoehner
open MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {N : ℕ} [NeZero N]
variable (H : HaarData E)
local instance : IsProbabilityMeasure H.σ := H.probS

lemma opt_bound (K : Body E) (a : Fin N → E) (ha : a ∈ feasible K N) : polyMean H.σ a≤optimum H.σ K N := by
  apply le_csSup _ (mem_image_of_mem _ ha)
  exact ((isCompact_pi_infinite (s:=fun _ : Fin N => K.carrier) (fun _ => K.compact)).image (tuple_cont H.σ)).bddAbove

lemma scaled_score (c:E) {r:ℝ} (hr:0≤r) (a : Fin N→E) (u:E) :
    score (fun i => c+r • a i) u = ⟪c,u⟫_ℝ+r*score a u := by
  apply le_antisymm
  · apply score_le
    intro i
    rw [inner_add_left,real_inner_smul_left]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (score_ge a u i) hr)
  · obtain ⟨i,hi⟩ := score_attains a u
    rw [← hi,← real_inner_smul_left,← inner_add_left]
    exact score_ge (fun j => c+r • a j) u i

lemma scaled_poly (c:E) {r:ℝ} (hr:0≤r) (a : Fin N→E) :
    polyMean H.σ (fun i => c+r • a i)=r*polyMean H.σ a := by
  unfold polyMean
  simp_rw [scaled_score c hr a]
  rw [integral_add ((sphere_integrable H.σ).const_inner c) ((score_int H.σ a).const_mul r),
    integral_const_mul,linear_mean_zero H,zero_add]

lemma scaled_ball_mem (c:E) {r:ℝ} (hr:0<r) {x:E} (hx : x∈(unitBall : Body E).carrier) :
    c+r • x ∈ (ballBody c r hr).carrier := by
  change dist x (0:E) ≤ 1 at hx
  rw [dist_zero_right] at hx
  change dist (c+r • x) c≤r
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  nlinarith [mul_le_mul_of_nonneg_left hx hr.le]

lemma unscaled_ball_mem (c:E) {r:ℝ} (hr:0<r) {x:E} (hx : x∈(ballBody c r hr).carrier) :
    r⁻¹ • (x-c) ∈ (unitBall : Body E).carrier := by
  change dist x c≤r at hx
  change dist (r⁻¹ • (x-c)) 0≤1
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  rw [dist_eq_norm] at hx
  exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr.le)).trans_eq (inv_mul_cancel₀ hr.ne')

lemma opt_ball (c : E) (r : ℝ) (hr:0<r) : optimum H.σ (ballBody c r hr) N=r*optimum H.σ (unitBall : Body E) N := by
  obtain ⟨a,ha,ha'⟩ := opt_exists H.σ (unitBall : Body E) N
  obtain ⟨b,hb,hb'⟩ := opt_exists H.σ (ballBody c r hr) N
  have hA := opt_bound H (ballBody c r hr) (fun i => c+r • a i) (fun i => scaled_ball_mem c hr (ha i))
  rw [scaled_poly H c hr.le,ha'] at hA
  have hB := opt_bound H (unitBall : Body E) (fun i => r⁻¹ • (b i-c)) (fun i => unscaled_ball_mem c hr (hb i))
  have he : (fun i : Fin N => c+r • (r⁻¹ • (b i-c)))=b := by
    funext i
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_comm,sub_add_cancel]
  have hmul := scaled_poly H c hr.le (fun i => r⁻¹ • (b i-c))
  rw [he,hb'] at hmul
  exact le_antisymm (hmul.trans_le (mul_le_mul_of_nonneg_left hB hr.le)) hA

lemma opt_congr (K B : Body E) (he : K.carrier = B.carrier) : optimum H.σ K N=optimum H.σ B N := by
  simp [optimum,feasible,he]
lemma mean_congr (K B : Body E) (he : K.carrier = B.carrier) : mean H.σ K=mean H.σ B := by
  simp [mean,support,he]

lemma ball_equality (K : Body E) (c:E) (r:ℝ) (hr:0<r) (he : K.carrier=(ballBody c r hr).carrier) :
    optimum H.σ K N = mean H.σ K*optimum H.σ (unitBall : Body E) N := by
  rw [opt_congr H K _ he,mean_congr H K _ he,mean_ball H,opt_ball H]

end
end Hoehner

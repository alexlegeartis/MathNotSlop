import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
open scoped ENNReal BigOperators
open Filter Set Finset Topology
namespace KMW
noncomputable section

abbrev Seq := lp (fun _ : ℕ=>ℂ) ∞
abbrev Coeff := lp (fun _ : ℕ=>ℂ) 1

def boundedSeq (x : ℕ→ℂ) (C : ℝ) (hx : ∀ n,‖x n‖≤C) : Seq :=
  ⟨x,memℓp_infty ⟨C,by rintro _ ⟨i,rfl⟩; exact hx i⟩⟩
def coeff (x : ℕ→ℂ) (hx : Summable fun n=>‖x n‖) : Coeff :=
  ⟨x,memℓp_gen (by simpa using hx)⟩
lemma coeff_summable (b : Coeff) : Summable (fun n=>‖b n‖) := by
  simpa using (lp.memℓp b).summable (by simp : 0<(1:ENNReal).toReal)
lemma coeff_norm (b : Coeff) : ‖b‖=∑' n,‖b n‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp : 0<(1:ENNReal).toReal)]; simp
lemma seq_bound (x : Seq) (n : ℕ) : ‖x n‖≤‖x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero x n

def disk := {z : ℂ | ‖z‖≤1}
def odisk := {z : ℂ | ‖z‖<1}
lemma odisk_to_disk {z : ℂ} (hz : z∈odisk) : z∈disk := (show ‖z‖<1 from hz).le
abbrev Circ := ↥(Metric.sphere (0:ℂ) 1)
lemma circ_norm (u : Circ) : ‖(u:ℂ)‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using u.property
def moment (z : ℂ) (hz : z∈disk) : Seq :=
  boundedSeq (fun n=>z^(n+1)) 1 (fun n=>by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz)
@[simp] lemma moment_coord (z : ℂ) (hz : z∈disk) (n : ℕ) : moment z hz n=z^(n+1) := rfl
lemma moment_norm (z : ℂ) (hz : z∈disk) : ‖moment z hz‖≤1 :=
  lp.norm_le_of_forall_le zero_le_one fun n=>by rw [moment_coord,norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz

/-- The actual closed convex hull in the ambient sup-norm space, indexed from n=1. -/
def body : Set Seq := closure (convexHull ℝ (Set.range fun z : odisk=>moment z.1 (odisk_to_disk z.2)))
lemma body_closed : IsClosed body := isClosed_closure
lemma body_convex : Convex ℝ body := (convex_convexHull ℝ _).closure
lemma moment_mem (z : ℂ) (hz : z∈odisk) : moment z (odisk_to_disk hz)∈body := subset_closure (subset_convexHull ℝ _ ⟨⟨z,hz⟩,rfl⟩)
lemma body_norm (x : Seq) (hx : x∈body) : ‖x‖≤1 := by
  have H : body⊆Metric.closedBall (0:Seq) 1 := by
    apply closure_minimal _ Metric.isClosed_closedBall
    apply convexHull_min (fun x hx=>?_) (convex_closedBall _ _)
    obtain ⟨z,rfl⟩ := hx
    simpa [Metric.mem_closedBall,dist_zero_right] using moment_norm z.1 (odisk_to_disk z.2)
  simpa [Metric.mem_closedBall,dist_zero_right] using H hx

def pairing (b : Coeff) (x : Seq) : ℂ := ∑' n,b n*x n
lemma pair_abs_summable (b : Coeff) (x : Seq) : Summable (fun n=>‖b n*x n‖) := by
  refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>?_) ((coeff_summable b).mul_right ‖x‖)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (seq_bound x n) (norm_nonneg _)
lemma pair_summable (b : Coeff) (x : Seq) : Summable (fun n=>b n*x n) := (pair_abs_summable b x).of_norm
lemma pair_bound (b : Coeff) (x : Seq) : ‖pairing b x‖≤‖b‖*‖x‖ := by
  unfold pairing
  apply (norm_tsum_le_tsum_norm (pair_abs_summable b x)).trans
  rw [coeff_norm,←tsum_mul_right]
  exact (pair_abs_summable b x).tsum_le_tsum (fun n=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (seq_bound x n) (norm_nonneg _)) ((coeff_summable b).mul_right _)

lemma pair_add (b : Coeff) (x y : Seq) : pairing b (x+y)=pairing b x+pairing b y := by
  unfold pairing
  simp only [lp.coeFn_add,Pi.add_apply,mul_add]
  exact (pair_summable b x).tsum_add (pair_summable b y)
lemma pair_smul (b : Coeff) (a : ℂ) (x : Seq) : pairing b (a•x)=a*pairing b x := by
  unfold pairing
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,←mul_assoc]
  simp_rw [mul_comm (b _) a,mul_assoc]
  rw [tsum_mul_left]
def pairCLM (b : Coeff) : Seq→L[ℂ] ℂ :=
  (show Seq→ₗ[ℂ] ℂ from ⟨⟨pairing b,pair_add b⟩,fun a x=>by simpa only [smul_eq_mul,RingHom.id_apply] using pair_smul b a x⟩).mkContinuous ‖b‖ (pair_bound b)
@[simp] lemma pairCLM_apply (b : Coeff) (x : Seq) : pairCLM b x=pairing b x := rfl

def value (b : Coeff) (z : ℂ) : ℂ := ∑' n,b n*z^(n+1)
lemma pair_moment (b : Coeff) (z : ℂ) (hz : z∈disk) : pairing b (moment z hz)=value b z := rfl

def ModSupport (b : Coeff) : Prop := b≠0 ∧ ∃ y∈body,∀ x∈body,‖pairing b x‖≤‖pairing b y‖
lemma body_bound_from_disk (b : Coeff) (M : ℝ) (hM : ∀ z∈odisk,‖value b z‖≤M) :
    ∀ x∈body,‖pairing b x‖≤M := by
  let L : Seq→L[ℝ] ℂ := (pairCLM b).restrictScalars ℝ
  have H : body⊆L ⁻¹' Metric.closedBall (0:ℂ) M := by
    apply closure_minimal _ (Metric.isClosed_closedBall.preimage L.continuous)
    apply convexHull_min _ ((convex_closedBall (0:ℂ) M).linear_preimage L.toLinearMap)
    rintro _ ⟨z,rfl⟩
    simpa [L,Metric.mem_closedBall,dist_zero_right,pair_moment] using hM z.1 z.2
  intro x hx
  simpa [L,Metric.mem_closedBall,dist_zero_right] using H hx
end
end KMW

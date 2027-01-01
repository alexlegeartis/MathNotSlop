import Uniq
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
open scoped lp Topology InnerProductSpace ENNReal
open Filter Set
namespace Barnes

abbrev L2 := lp (fun _ : ℕ => ℂ) 2
instance : Nontrivial L2 := by
  refine ⟨⟨lp.single 2 0 1,0,?_⟩⟩
  intro h; have h0:=congrArg (fun x:L2=>x 0) h
  simp at h0

def z (i:ℕ):ℂ:=((1/((i:ℝ)+1):ℝ):ℂ)
lemma z_ne (i:ℕ):z i≠0:=by
  unfold z; exact_mod_cast (show 1/((i:ℝ)+1)≠0 by positivity)
lemma z_norm (i:ℕ):‖z i‖≤1:=by
  unfold z; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i])
lemma z_star (i:ℕ):star (z i)=z i:=by simp [z]
lemma z_limit : Tendsto z atTop (𝓝 0):=by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).ofReal
  change Tendsto (fun n:ℕ=>((1/((n:ℝ)+1):ℝ):ℂ)) atTop (𝓝 0)
  simpa only [Complex.ofReal_zero] using h

def diagVec (x:L2):L2:=⟨fun i=>z i*x i,(lp.memℓp x).mono' (fun i=>by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (z_norm i))⟩
lemma diagVec_apply (x:L2) (i:ℕ):diagVec x i=z i*x i:=rfl

def diagLM:L2→ₗ[ℂ]L2 where
  toFun:=diagVec
  map_add' x y:=by ext i; simp [diagVec_apply,mul_add]
  map_smul' c x:=by ext i; simp [diagVec_apply,smul_eq_mul,mul_left_comm]

def diagOp:Op L2:=diagLM.mkContinuous 1 (fun x=>by
  rw [one_mul]
  change ‖diagVec x‖≤‖x‖
  exact lp.norm_mono (by norm_num : (2:ENNReal)≠0) (fun i=>by rw [diagVec_apply,norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (z_norm i)))

lemma diag_apply (x:L2) (i:ℕ):diagOp x i=z i*x i:=rfl
lemma diag_norm : ‖diagOp‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x; rw [one_mul]
  change ‖diagVec x‖≤‖x‖
  exact lp.norm_mono (by norm_num : (2:ENNReal)≠0) (fun i=>by rw [diagVec_apply,norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (z_norm i))

lemma diag_selfadjoint : IsSelfAdjoint diagOp:=by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪diagOp x,y⟫_ℂ=⟪x,diagOp y⟫_ℂ
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr; intro i
  rw [diag_apply,diag_apply]
  change ⟪z i • x i,y i⟫_ℂ=⟪x i,z i • y i⟫_ℂ
  rw [inner_smul_left,inner_smul_right,show (starRingEnd ℂ) (z i)=z i from z_star i]

lemma diag_pow_apply (n:ℕ) (x:L2) (i:ℕ):((diagOp^n:Op L2) x) i=(z i)^n*x i:=by
  induction n with
  | zero=> simp
  | succ n ih=>
    rw [pow_succ',ContinuousLinearMap.mul_apply,diag_apply,ih,pow_succ']
    ring

lemma diag_eval (w:Wiener) (f:w.A) (i:ℕ):
    evalAlg w diagOp diag_norm f (lp.single 2 i 1) i=evalSeq (z i) (w.coef f):=by
  let L:Op L2→L[ℂ]ℂ:=(lp.evalCLM ℂ (fun _ : ℕ=>ℂ) 2 i).comp (ContinuousLinearMap.apply ℂ L2 (lp.single 2 i 1))
  have hs:=eval_summable diag_norm (w.summable f)
  change L (evalSeq diagOp (w.coef f))=evalSeq (z i) (w.coef f)
  unfold evalSeq
  rw [L.map_tsum hs]
  apply tsum_congr; intro n
  rw [map_smul]
  change w.coef f n • ((diagOp^n:Op L2) (lp.single 2 i 1)) i=w.coef f n • (z i)^n
  rw [diag_pow_apply,lp.single_apply_self,mul_one]

lemma diag_faithful (w:Wiener):Function.Injective (evalAlg w diagOp diag_norm):=by
  have H:∀ f:w.A,evalAlg w diagOp diag_norm f=0→f=0:=by
    intro f hf; apply w.coef_inj; funext k
    rw [w.coef_zero]
    apply zero_of_small_evals (w.summable f) z z_limit z_ne z_norm
    intro i; rw [←diag_eval w f i,hf]; rfl
  intro f g h
  exact sub_eq_zero.mp (H (f-g) (by rw [map_sub,h,sub_self]))

lemma diag_star (w:Wiener) (f:w.A):
    evalAlg w diagOp diag_norm (star f)=star (evalAlg w diagOp diag_norm f):=by
  rw [evalAlg_apply,evalAlg_apply]
  unfold evalSeq
  rw [tsum_star]
  apply tsum_congr; intro n
  rw [w.coef_star,star_smul,star_pow,diag_selfadjoint.star_eq]

end Barnes

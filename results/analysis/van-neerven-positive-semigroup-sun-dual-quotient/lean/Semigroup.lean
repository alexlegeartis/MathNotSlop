import Weights
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.ContinuousMap.Lattice
open Set Filter Finset
open scoped OnePoint Topology
namespace VN
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜]

abbrev Q := Set.Icc (0:ℝ) 1
def qOne : Q := ⟨1,zero_le_one,le_rfl⟩
def qMul (q r : Q) : Q := ⟨(q:ℝ)*(r:ℝ), mul_nonneg q.2.1 r.2.1,
  by simpa using mul_le_mul q.2.2 r.2.2 r.2.1 zero_le_one⟩

def mapOf (q : Q) (f : E 𝕜) : E 𝕜 :=
  OnePoint.continuousMapMkNat (V (q:ℝ) f) (limitVal (q:ℝ) f) (V_tendsto q.2.1 q.2.2 f)
@[simp] lemma mapOf_nat (q : Q) (f : E 𝕜) (n : ℕ) : mapOf q f (↑n) = V (q:ℝ) f n := rfl
@[simp] lemma mapOf_inf (q : Q) (f : E 𝕜) : mapOf q f ∞ = limitVal (q:ℝ) f := rfl
lemma mapOf_norm (q : Q) (f : E 𝕜) : ‖mapOf q f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  induction x using OnePoint.rec with
  | coe n => exact V_norm q.2.1 q.2.2 f n
  | infty =>
    rw [mapOf_inf]
    exact le_of_tendsto (V_tendsto q.2.1 q.2.2 f).norm
      (Eventually.of_forall (V_norm q.2.1 q.2.2 f))

def qLinear (q : Q) : E 𝕜 →ₗ[𝕜] E 𝕜 where
  toFun := mapOf q
  map_add' f g := by
    apply eq_nat
    intro n
    simpa only [mapOf_nat,ContinuousMap.add_apply] using V_add (q:ℝ) f g n
  map_smul' c f := by
    apply eq_nat
    intro n
    simpa only [mapOf_nat,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply] using V_smul (q:ℝ) c f n

def A (q : Q) : E 𝕜 →L[𝕜] E 𝕜 :=
  (qLinear q).mkContinuous 1 (by intro f; change ‖mapOf q f‖ ≤ 1*‖f‖; simpa using mapOf_norm q f)
@[simp] lemma A_apply (q : Q) (f : E 𝕜) : A q f = mapOf q f := rfl
lemma A_contract (q : Q) (f : E 𝕜) : ‖A q f‖ ≤ ‖f‖ := mapOf_norm q f
lemma A_opNorm (q : Q) : ‖(A q : E 𝕜 →L[𝕜] E 𝕜)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f; simpa using A_contract q f
lemma A_one (f : E 𝕜) : A qOne f = f := by
  apply eq_nat
  intro n
  exact V_one f n
lemma A_mul (q r : Q) (f : E 𝕜) : A (qMul q r) f = A q (A r f) := by
  apply eq_nat
  intro n
  change V ((q:ℝ)*(r:ℝ)) f n = V (q:ℝ) (mapOf r f) n
  exact (V_mul (fun _ => rfl) n).symm
lemma A_const (q : Q) (c : 𝕜) : A q (ContinuousMap.const K c) = ContinuousMap.const K c := by
  apply eq_nat
  intro n
  exact V_const (q:ℝ) c n
lemma A_pos (q : Q) {f : E ℝ} (hf : ∀ x, 0 ≤ f x) : ∀ x, 0 ≤ A q f x := by
  intro x
  induction x using OnePoint.rec with
  | coe n => exact V_pos q.2.1 q.2.2 hf n
  | infty =>
    change 0 ≤ limitVal (q:ℝ) f
    exact ge_of_tendsto (V_tendsto q.2.1 q.2.2 f) (Eventually.of_forall (V_pos q.2.1 q.2.2 hf))

lemma V_tail (q : ℝ) (N n : ℕ) : V q (tail N : E 𝕜) n = ((q^N:ℝ):𝕜)*tail N (↑n) := by
  induction n with
  | zero =>
    rw [V_zero,tail_nat]
    by_cases h : 0 < N
    · simp [h]
    · have hN : N = 0 := by omega
      simp [hN]
  | succ n ih =>
    rw [V_succ,ih]
    simp only [tail_nat]
    by_cases h : n < N
    · by_cases h' : n+1 < N
      · simp [h,h']
      · have he : n+1=N := by omega
        simp [h,h',he]
    · have h' : ¬ n+1 < N := by omega
      simp [h,h']

lemma A_tail (q : Q) (N : ℕ) : A q (tail N : E 𝕜) = (( (q:ℝ)^N : ℝ):𝕜) • tail N := by
  apply eq_nat
  intro n
  simpa only [A_apply,mapOf_nat,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply] using V_tail (q:ℝ) N n

/-- Positive time parameter, q=e^{-t}. -/
def qTime (t : NNReal) : Q := ⟨Real.exp (-(t:ℝ)), (Real.exp_pos _).le,
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2)⟩
lemma qTime_zero : qTime 0 = qOne := Subtype.ext (by simp [qTime,qOne])
lemma qTime_add (s t : NNReal) : qTime (s+t) = qMul (qTime s) (qTime t) := by
  apply Subtype.ext
  change Real.exp (-(↑s+↑t:ℝ)) = Real.exp (-(s:ℝ))*Real.exp (-(t:ℝ))
  rw [neg_add,Real.exp_add]
lemma qTime_lt_one {t : NNReal} (ht : 0 < t) : (qTime t : ℝ) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by exact_mod_cast ht))

def T (t : NNReal) : E 𝕜 →L[𝕜] E 𝕜 := A (qTime t)
lemma T_zero (f : E 𝕜) : T 0 f = f := by rw [T,qTime_zero]; exact A_one f
lemma T_add (s t : NNReal) (f : E 𝕜) : T (s+t) f = T s (T t f) := by
  simp only [T,qTime_add,A_mul]
lemma T_contract (t : NNReal) (f : E 𝕜) : ‖T t f‖ ≤ ‖f‖ := A_contract _ _
lemma T_opNorm (t : NNReal) : ‖(T t : E 𝕜 →L[𝕜] E 𝕜)‖ ≤ 1 := A_opNorm _
lemma T_const (t : NNReal) (c : 𝕜) : T t (ContinuousMap.const K c) = ContinuousMap.const K c := A_const _ _
lemma T_pos (t : NNReal) {f : E ℝ} (hf : ∀ x, 0 ≤ f x) : ∀ x, 0 ≤ T t f x := A_pos _ hf
lemma T_tail (t : NNReal) (N : ℕ) :
    T t (tail N : E 𝕜) = (((qTime t:ℝ)^N:ℝ):𝕜) • tail N := A_tail _ _
#print axioms T_add
#print axioms T_pos
#print axioms T_tail
end
end VN

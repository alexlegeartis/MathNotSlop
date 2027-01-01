import Banach
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.LinearAlgebra.Prod
namespace KMP
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

abbrev Sum1 (E F : Type*) := WithLp 1 (E × F)
def lpEquiv : Sum1 E F ≃ₗ[ℝ] E×F := WithLp.linearEquiv 1 ℝ (E×F)
def inL : E →L[ℝ] Sum1 E F :=
  ((lpEquiv (E:=E) (F:=F)).symm.toLinearMap.comp (LinearMap.inl ℝ E F)).toContinuousLinearMap
def inR : F →L[ℝ] Sum1 E F :=
  ((lpEquiv (E:=E) (F:=F)).symm.toLinearMap.comp (LinearMap.inr ℝ E F)).toContinuousLinearMap

@[simp] lemma inL_apply (x:E) : inL (F:=F) x=WithLp.toLp 1 (x,0) := rfl
@[simp] lemma inR_apply (y:F) : inR (E:=E) y=WithLp.toLp 1 (0,y) := rfl
@[simp] lemma norm_inL (x:E) : ‖inL (F:=F) x‖=‖x‖ := by
  rw [inL_apply,WithLp.prod_norm_eq_of_L1]
  simp
@[simp] lemma norm_inR (y:F) : ‖inR (E:=E) y‖=‖y‖ := by
  rw [inR_apply,WithLp.prod_norm_eq_of_L1]
  simp
lemma splitLp (p:Sum1 E F) : inL (F:=F) p.fst+inR (E:=E) p.snd=p := by
  apply (lpEquiv (E:=E) (F:=F)).injective
  simp [lpEquiv]
  rfl

def diagOp (S:Operator E) (R:Operator F) : Operator (Sum1 E F) :=
  (((lpEquiv (E:=E) (F:=F)).symm.toLinearMap.comp
      (S.toLinearMap.prodMap R.toLinearMap)).comp lpEquiv.toLinearMap).toContinuousLinearMap

@[simp] lemma diag_apply (S:Operator E) (R:Operator F) (p:Sum1 E F) :
    diagOp S R p=WithLp.toLp 1 (S p.fst,R p.snd) := rfl
@[simp] lemma diag_fst (S:Operator E) (R:Operator F) (p:Sum1 E F) :
    (diagOp S R p).fst=S p.fst := rfl
@[simp] lemma diag_snd (S:Operator E) (R:Operator F) (p:Sum1 E F) :
    (diagOp S R p).snd=R p.snd := rfl

lemma normRestrictL (f:Dual (Sum1 E F)) (h:‖f‖≤1) :
    ‖f.comp (inL (F:=F))‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [ContinuousLinearMap.comp_apply,one_mul]
  calc
    ‖f (inL (F:=F) x)‖ ≤ ‖f‖ * ‖inL (F:=F) x‖ := f.le_opNorm _
    _ ≤ 1*‖x‖ := by rw [norm_inL]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = ‖x‖ := one_mul _
lemma normRestrictR (f:Dual (Sum1 E F)) (h:‖f‖≤1) :
    ‖f.comp (inR (E:=E))‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [ContinuousLinearMap.comp_apply,one_mul]
  calc
    ‖f (inR (E:=E) y)‖ ≤ ‖f‖ * ‖inR (E:=E) y‖ := f.le_opNorm _
    _ ≤ 1*‖y‖ := by rw [norm_inR]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = ‖y‖ := one_mul _

lemma restrict_sum (f:Dual (Sum1 E F)) (p:Sum1 E F) :
    f p=(f.comp (inL (F:=F))) p.fst+(f.comp (inR (E:=E))) p.snd := by
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← map_add,splitLp]

lemma finrank_sum1 : Module.finrank ℝ (Sum1 E F)=Module.finrank ℝ E+Module.finrank ℝ F := by
  rw [(lpEquiv (E:=E) (F:=F)).finrank_eq,Module.finrank_prod]

end

/-- Payá-Albert, Lemma 5; restated in Kim–Lee–Martín–Merí,
arXiv:1604.06198v1, Lemma 2.10. Only the diagonal decomposition direction
is assumed. The converse is proved separately for the actual l1 sum. -/
def AbsoluteDiagonalInput : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    ∀ T:Z (Sum1 E F), ∃ (S:Z E) (R:Z F),
      ∀ p:Sum1 E F, T.val p=WithLp.toLp 1 (S.val p.fst,R.val p.snd)
end KMP

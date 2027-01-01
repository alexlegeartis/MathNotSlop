import Separable
noncomputable section
open scoped lp ENNReal
open Finset Set TopologicalSpace
namespace Barnes

-- Classical analytic Wiener algebra, Mortini--von Renteln (1989), p.220:
-- absolutely summable Taylor coefficients, pointwise multiplication and
-- ℓ¹ norm. The star operation and separability are constructed below.
structure WienerBase where
  A : Type
  [ring : NormedCommRing A]
  [normOne : NormOneClass A]
  [alg : NormedAlgebra ℂ A]
  [complete : CompleteSpace A]
  coef : A→ℕ→ℂ
  coef_inj : Function.Injective coef
  summable : ∀ f, Summable (fun n=>‖coef f n‖)
  onto : ∀ c:ℕ→ℂ, Summable (fun n=>‖c n‖)→∃ f:A,coef f=c
  norm_eq : ∀ f,‖f‖=∑' n,‖coef f n‖
  coef_zero : ∀ n,coef 0 n=0
  coef_one : ∀ n,coef 1 n=if n=0 then 1 else 0
  coef_add : ∀ f g n,coef (f+g) n=coef f n+coef g n
  coef_smul : ∀ c:ℂ,∀ f n,coef (c•f) n=c*coef f n
  coef_mul : ∀ f g n,coef (f*g) n=∑ ij∈antidiagonal n,coef f ij.1*coef g ij.2

attribute [instance] WienerBase.ring WienerBase.normOne WienerBase.alg WienerBase.complete
def WienerBasePrior : Prop := Nonempty WienerBase

def WienerBase.conj (w:WienerBase) (f:w.A):w.A:=
  (w.onto (fun n=>star (w.coef f n)) (by simp_rw [norm_star]; exact w.summable f)).choose
lemma WienerBase.coef_conj (w:WienerBase) (f:w.A) (n:ℕ):
    w.coef (w.conj f) n=star (w.coef f n):=by
  unfold WienerBase.conj
  exact congrArg (fun c:ℕ→ℂ=>c n) (w.onto (fun n=>star (w.coef f n)) (by simp_rw [norm_star]; exact w.summable f)).choose_spec

def WienerBase.starRing (w:WienerBase):StarRing w.A where
  star:=w.conj
  star_involutive f:=by
    apply w.coef_inj; funext n
    rw [w.coef_conj,w.coef_conj,star_star]
  star_add f g:=by
    apply w.coef_inj; funext n
    rw [w.coef_conj,w.coef_add,w.coef_add,w.coef_conj,w.coef_conj,star_add]
  star_mul f g:=by
    apply w.coef_inj; funext n
    rw [mul_comm (w.conj g) (w.conj f),w.coef_conj,w.coef_mul,w.coef_mul,star_sum]
    apply sum_congr rfl; intro ij hij
    rw [w.coef_conj,w.coef_conj,star_mul,mul_comm]

def WienerBase.starModule (w:WienerBase):@StarModule ℂ w.A _ w.starRing.toStarMul.toInvolutiveStar.toStar _ :=by
  letI:=w.starRing
  constructor; intro c f
  change w.conj (c•f)=star c • w.conj f
  apply w.coef_inj; funext n
  rw [w.coef_conj,w.coef_smul,w.coef_smul,w.coef_conj,star_mul,mul_comm]

def WienerBase.toLp (w:WienerBase) (f:w.A):L1:=
  ⟨w.coef f,(memℓp_gen_iff (by norm_num : 0<(1:ENNReal).toReal)).mpr (by simpa using w.summable f)⟩
lemma WienerBase.toLp_apply (w:WienerBase) (f:w.A) (i:ℕ):w.toLp f i=w.coef f i:=rfl

def WienerBase.toLpLM (w:WienerBase):w.A→ₗ[ℂ]L1 where
  toFun:=w.toLp
  map_add' f g:=by ext i; simp [w.toLp_apply,w.coef_add]
  map_smul' c f:=by ext i; simp [w.toLp_apply,w.coef_smul,smul_eq_mul]

def WienerBase.toLpLI (w:WienerBase):w.A→ₗᵢ[ℂ]L1 where
  toLinearMap:=w.toLpLM
  norm_map' f:=by
    change ‖w.toLp f‖=‖f‖
    rw [lp.norm_eq_tsum_rpow (by norm_num),w.norm_eq]
    simp [w.toLp_apply]

lemma WienerBase.toLp_surj (w:WienerBase):Function.Surjective w.toLpLI:=by
  intro x
  have H:Summable (fun n=>‖x n‖):=by simpa using (lp.memℓp x).summable (by norm_num : 0<(1:ENNReal).toReal)
  obtain ⟨f,hf⟩:=w.onto (fun n=>x n) H
  use f
  ext n; exact congrArg (fun c:ℕ→ℂ=>c n) hf

lemma WienerBase.separable (w:WienerBase):SeparableSpace w.A:=by
  letI:SeparableSpace L1:=l1_separable
  let e:=LinearIsometryEquiv.ofSurjective w.toLpLI w.toLp_surj
  exact e.symm.surjective.denseRange.separableSpace e.symm.continuous

def WienerBase.toWiener (w:WienerBase):Wiener where
  A:=w.A
  ring:=w.ring
  normOne:=w.normOne
  alg:=w.alg
  complete:=w.complete
  separable:=w.separable
  starRing:=w.starRing
  starModule:=w.starModule
  coef:=w.coef
  coef_inj:=w.coef_inj
  summable:=w.summable
  onto:=w.onto
  norm_eq:=w.norm_eq
  coef_zero:=w.coef_zero
  coef_one:=w.coef_one
  coef_add:=w.coef_add
  coef_smul:=w.coef_smul
  coef_mul:=w.coef_mul
  coef_star:=w.coef_conj

theorem wienerPrior_of_base (h:WienerBasePrior):WienerPrior:=by
  obtain ⟨w⟩:=h; exact ⟨w.toWiener⟩

end Barnes

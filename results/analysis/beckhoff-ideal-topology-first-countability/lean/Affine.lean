import QuotientSeminorm
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set TopologicalSpace
namespace Beckhoff
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def evIn (h : H) : UniformAlg H := ⟨ev h,ev_mem_uniform h⟩
theorem jet_ev (hc : CauchyCoeff) (h : H) : jet hc (evIn h)=make 0 h := by
  let g : Pbar H := ⟨generator h,Pbar_generator h⟩
  have he : jetEquiv hc g=evIn h := rfl
  rw [← he]
  change secondProj H ((jetEquiv hc).symm (jetEquiv hc g))=_
  rw [AlgEquiv.symm_apply_apply]
  rfl
def affineFun (a : A H) : UniformAlg H :=
  algebraMap ℂ (UniformAlg H) (scalar a)+evIn (vec a)
theorem affine_eval (a : A H) (f : K H) : (affineFun a).val f=scalar a+f.val (vec a) := rfl
theorem affine_jet (hc : CauchyCoeff) (a : A H) : jet hc (affineFun a)=a := by
  unfold affineFun
  rw [map_add,jet_ev,AlgHom.commutes]
  apply A_ext <;> simp [scalar_algMap,vec_algMap]
theorem affine_add (a b : A H) : affineFun (a+b)=affineFun a+affineFun b := by
  apply Subtype.ext
  ext f
  change (affineFun (a+b)).val f=(affineFun a).val f+(affineFun b).val f
  simp only [affine_eval,scalar_add,vec_add,ball_add]
  ring
theorem affine_smul (c : ℂ) (a : A H) : affineFun (c • a)=c • affineFun a := by
  apply Subtype.ext
  ext f
  change (affineFun (c • a)).val f=c*(affineFun a).val f
  simp only [affine_eval,scalar_smul,vec_smul,ball_smul]
  ring
theorem affine_bound (a : A H) : ‖affineFun a‖≤‖a‖ := by
  change ‖(affineFun a).val‖≤‖a‖
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun f => ?_
  rw [affine_eval,A_norm]
  exact (norm_add_le _ _).trans (add_le_add (le_refl _) (ball_bound f (vec a)))
def affine (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    A H→L[ℂ]UniformAlg H :=
  (show A H→ₗ[ℂ]UniformAlg H from ⟨⟨affineFun,affine_add⟩,affine_smul⟩).mkContinuous 1
    (fun a => by change ‖affineFun a‖≤1*‖a‖; rw [one_mul]; exact affine_bound a)
theorem affine_rightInverse (hc : CauchyCoeff) : Function.RightInverse (affine H) (jet hc) :=
  affine_jet hc
/-- Evaluations are surjective continuous complex characters and separate
every nonzero function, the defining semisimplicity property for this
commutative Banach algebra. -/
def evaluation (f : K H) : UniformAlg H →ₐ[ℂ] ℂ :=
  (ContinuousMap.evalAlgHom ℂ ℂ f).comp (UniformAlg H).val
theorem evaluation_onto (f : K H) : Function.Surjective (evaluation f) :=
  fun c => ⟨algebraMap ℂ (UniformAlg H) c,(evaluation f).commutes c⟩
theorem evaluation_cont (f : K H) : Continuous (evaluation f) :=
  (continuous_eval_const f).comp continuous_subtype_val
theorem evaluation_detects (a : UniformAlg H) (ha : a≠0) : ∃ f : K H, evaluation f a≠0 := by
  by_contra! h
  apply ha
  apply Subtype.ext
  ext f
  exact h f
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
theorem line_phase (q : QData B H) (v w : Sphere H) (c : ℂ) (hc : c≠0)
    (he : w.val=c • v.val) : line q v=line q w := by
  apply Subtype.ext
  ext a
  rw [line_mem,line_mem]
  constructor
  · rintro ⟨h0,d,hd⟩
    exact ⟨h0,d*c⁻¹,by rw [he,smul_smul,mul_assoc,inv_mul_cancel₀ hc,mul_one,hd]⟩
  · rintro ⟨h0,d,hd⟩
    exact ⟨h0,d*c,by rw [hd,he,smul_smul]⟩
theorem excluded_phase (q : QData B H) (U : Set (Id B)) (v w : Sphere H)
    (hv : v∈Excluded q U) (he : ∃ c : ℂ, w.val=c • v.val) : w∈Excluded q U := by
  obtain ⟨c,hc⟩ := he
  have hn : c≠0 := by
    intro hz
    rw [hz,zero_smul] at hc
    have hh := w.2
    rw [hc,norm_zero] at hh
    norm_num at hh
  change line q w∉U
  rw [← line_phase q v w c hn hc]
  exact hv
end
end Beckhoff

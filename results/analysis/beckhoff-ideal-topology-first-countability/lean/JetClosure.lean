import JetPoly
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set TopologicalSpace
namespace Beckhoff
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def Pbar (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  (P H).topologicalClosure
theorem Pbar_closed : IsClosed (Pbar H : Set (JetPair H)) :=
  Subalgebra.isClosed_topologicalClosure _
theorem Pbar_generator (h : H) : generator h∈Pbar H :=
  Subalgebra.le_topologicalClosure _ (generator_mem h)
theorem jet_bound_closed (hc : CauchyCoeff) (p : Pbar H) :
    ‖p.val.2‖≤2*‖p.val.1‖ := by
  apply closure_minimal (s:=(P H : Set (JetPair H)))
    (t:={z : JetPair H | ‖z.2‖≤2*‖z.1‖})
    (jet_bound hc) (isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.norm))
  exact p.2
def firstProj (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Pbar H→ₐ[ℂ] C(K H,ℂ) := (AlgHom.fst ℂ _ _).comp (Pbar H).val
def secondProj (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Pbar H→ₐ[ℂ] A H := (AlgHom.snd ℂ _ _).comp (Pbar H).val
@[simp] theorem firstProj_apply (p : Pbar H) : firstProj H p=p.val.1 := rfl
@[simp] theorem secondProj_apply (p : Pbar H) : secondProj H p=p.val.2 := rfl
theorem first_antilipschitz (hc : CauchyCoeff) : AntilipschitzWith 2 (firstProj H) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro p q
  change dist p.val q.val≤((2:ℝ≥0):ℝ)*dist p.val.1 q.val.1
  rw [dist_eq_norm,dist_eq_norm]
  norm_num only [NNReal.coe_ofNat]
  change ‖(p-q).val‖≤(2:ℝ)*‖p.val.1-q.val.1‖
  rw [Prod.norm_def,max_le_iff]
  have h := jet_bound_closed hc (p-q)
  constructor
  · change ‖p.val.1-q.val.1‖≤2*‖p.val.1-q.val.1‖
    linarith only [norm_nonneg (p.val.1-q.val.1)]
  · exact h
theorem first_unifcont : UniformContinuous (firstProj H) :=
  uniformContinuous_fst.comp uniformContinuous_subtype_val
instance [CompleteSpace H] : CompleteSpace (Pbar H) := Pbar_closed.completeSpace_coe
def UniformAlg (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Subalgebra ℂ C(K H,ℂ) := (firstProj H).range
theorem uniform_closed [CompleteSpace H] (hc : CauchyCoeff) :
    IsClosed (UniformAlg H : Set C(K H,ℂ)) :=
  (first_antilipschitz hc).isClosed_range first_unifcont
def jetEquiv (hc : CauchyCoeff) : Pbar H ≃ₐ[ℂ] UniformAlg H :=
  AlgEquiv.ofBijective (firstProj H).rangeRestrict
    ⟨fun p q h => (first_antilipschitz (H:=H) hc).injective (show firstProj H p=firstProj H q from congrArg (fun z : UniformAlg H => z.val) h),
     (firstProj H).rangeRestrict_surjective⟩
def jet (hc : CauchyCoeff) : UniformAlg H →ₐ[ℂ] A H :=
  (secondProj H).comp (jetEquiv hc).symm.toAlgHom
theorem jet_bound_final (hc : CauchyCoeff) (f : UniformAlg H) : ‖jet hc f‖≤2*‖f‖ := by
  have h := jet_bound_closed hc ((jetEquiv hc).symm f)
  have he : firstProj H ((jetEquiv hc).symm f)=f.val := by
    have he0 := congrArg (fun z : UniformAlg H => z.val) ((jetEquiv hc).apply_symm_apply f)
    exact he0
  change ‖jet hc f‖≤2*‖firstProj H ((jetEquiv hc).symm f)‖ at h
  rw [he] at h
  exact h
theorem second_onto : Function.Surjective (secondProj H) := by
  intro a
  let p : Pbar H := ⟨generator (vec a),Pbar_generator _⟩ + algebraMap ℂ (Pbar H) (scalar a)
  refine ⟨p,?_⟩
  apply A_ext
  · change scalar (make 0 (vec a)+algebraMap ℂ (A H) (scalar a))=scalar a
    simp [scalar_algMap]
  · change vec (make 0 (vec a)+algebraMap ℂ (A H) (scalar a))=vec a
    simp [vec_algMap]
theorem jet_onto (hc : CauchyCoeff) : Function.Surjective (jet (H:=H) hc) :=
  second_onto.comp (jetEquiv hc).symm.surjective
theorem ev_mem_uniform (h : H) : ev h∈UniformAlg H :=
  ⟨⟨generator h,Pbar_generator h⟩,rfl⟩
theorem uniform_separates (x y : K H) (hxy : x≠y) :
    ∃ f : UniformAlg H, f.val x≠f.val y := by
  obtain ⟨h,hh⟩ := ev_separates x y hxy
  exact ⟨⟨ev h,ev_mem_uniform h⟩,hh⟩
def uniformQ (hc : CauchyCoeff) : QData (UniformAlg H) H :=
  ⟨jet hc,1,fun f => by
    change ‖jet hc f‖≤(((1:ℕ):ℝ)+1)*‖f‖
    norm_num only [Nat.cast_one,one_add_one_eq_two]
    exact jet_bound_final hc f,jet_onto hc⟩
end
end Beckhoff

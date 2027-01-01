import BlockBase
import Scale
namespace KMP
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma diag_mem (S:Z E) (R:Z F) : diagOp S.val R.val∈Z (Sum1 E F) := by
  intro p f hf
  let fL := f.comp (inL (F:=F))
  let fR := f.comp (inR (E:=E))
  have hfn : ‖f‖≤1 := hf.2.1.le
  have hL : ‖fL‖≤1 := normRestrictL f hfn
  have hR : ‖fR‖≤1 := normRestrictR f hfn
  have hp : fL p.fst+fR p.snd=‖p.fst‖+‖p.snd‖ := by
    change (f.comp (inL (F:=F))) p.fst+(f.comp (inR (E:=E))) p.snd=_
    rw [← restrict_sum, hf.2.2,← WithLp.prod_norm_eq_of_L1,hf.1]
  obtain ⟨hl,hr⟩ := split_support fL fR hL hR p.fst p.snd hp
  have eL := z_support S.property p.fst fL hL hl
  have eR := z_support R.property p.snd fR hR hr
  rw [restrict_sum f (diagOp S.val R.val p),diag_fst,diag_snd]
  change fL (S.val p.fst)+fR (R.val p.snd)=0
  rw [eL,eR,add_zero]

def diagZ : Z E × Z F →ₗ[ℝ] Z (Sum1 E F) where
  toFun p:=⟨diagOp p.1.val p.2.val,diag_mem p.1 p.2⟩
  map_add' p q := by
    apply Subtype.ext
    ext x
    apply (lpEquiv (E:=E) (F:=F)).injective
    simp [lpEquiv,diag_apply]
  map_smul' c p := by
    apply Subtype.ext
    ext x
    apply (lpEquiv (E:=E) (F:=F)).injective
    simp [lpEquiv,diag_apply]

lemma diagZ_inj : Function.Injective (diagZ (E:=E) (F:=F)) := by
  intro p q he
  apply Prod.ext
  · apply Subtype.ext
    ext x
    have H := congrArg (fun T:Z (Sum1 E F)=>(T.val (inL (F:=F) x)).fst) he
    simpa [diagZ] using H
  · apply Subtype.ext
    ext y
    have H := congrArg (fun T:Z (Sum1 E F)=>(T.val (inR (E:=E) y)).snd) he
    simpa [diagZ] using H

lemma diagZ_surj (h:AbsoluteDiagonalInput) : Function.Surjective (diagZ (E:=E) (F:=F)) := by
  intro T
  obtain ⟨S,R,he⟩ := h E F T
  refine ⟨(S,R),Subtype.ext ?_⟩
  ext p
  change diagOp S.val R.val p=T.val p
  exact (he p).symm

def diagEquiv (h:AbsoluteDiagonalInput) : (Z E × Z F) ≃ₗ[ℝ] Z (Sum1 E F) :=
  LinearEquiv.ofBijective (diagZ (E:=E) (F:=F)) ⟨diagZ_inj,diagZ_surj h⟩

theorem zdim_sum1 (h:AbsoluteDiagonalInput) :
    zdim (Sum1 E F)=zdim E+zdim F := by
  change Module.finrank ℝ (Z (Sum1 E F)) = Module.finrank ℝ (Z E) + Module.finrank ℝ (Z F)
  exact (diagEquiv (E:=E) (F:=F) h).finrank_eq.symm.trans Module.finrank_prod

end
end KMP

import Bern
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

noncomputable section
open Filter Finset Set Real
open scoped Topology BigOperators unitInterval ContinuousFunctionalCalculus
namespace Barnes

-- The standard spectral theorem's real isometric continuous functional
-- calculus on B(H). Mathlib proves this in the uncached Basic module.
def CFCPrior : Prop := ∀ (H:Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    IsometricContinuousFunctionalCalculus ℝ (Op H) IsSelfAdjoint

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [IsometricContinuousFunctionalCalculus ℝ (Op H) IsSelfAdjoint]

def psiCM : C(I,ℝ) := ⟨fun y=>psi (y:ℝ), (continuous_subtype_val.sub continuous_const).max continuous_const⟩
@[simp] lemma psiCM_apply (x:I):psiCM x=psi (x:ℝ):=rfl

lemma sq_mem_I (S:Op H) (hS:IsSelfAdjoint S) (hn:‖S‖≤1) (x:spectrum ℝ S):
    (x:ℝ)^2∈Icc (0:ℝ) 1:=by
  constructor
  · positivity
  · have h:‖(x:ℝ)‖≤‖S‖:=IsometricContinuousFunctionalCalculus.norm_spectrum_le S x.2 hS
    rw [Real.norm_eq_abs] at h
    rw [←sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (h.trans hn)
def specSq (S:Op H) (hS:IsSelfAdjoint S) (hn:‖S‖≤1):C(spectrum ℝ S,I):=
  ⟨fun x=>⟨(x:ℝ)^2,sq_mem_I S hS hn x⟩,by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.pow 2⟩

def idSpec (S:Op H):C(spectrum ℝ S,ℝ):=(ContinuousMap.id ℝ).restrict (spectrum ℝ S)

def bernReal (S:Op H) (n:ℕ):C(spectrum ℝ S,ℝ) :=
  ∑ j∈range (n+1),coeff n j • ((idSpec S)^(2*j)*(1-(idSpec S)^2)^(n-j))

lemma spec_bern_eq (S:Op H) (hS:IsSelfAdjoint S) (hn:‖S‖≤1) (n:ℕ):
    (bernsteinApproximation n psiCM).comp (specSq S hS hn) =
      bernReal S n:=by
  ext x
  rw [ContinuousMap.comp_apply,bernsteinApproximation.apply]
  unfold bernReal
  simp only [ContinuousMap.sum_apply,bernTerm,ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,idSpec,ContinuousMap.restrict_apply,ContinuousMap.id_apply]
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j hj
  simp only [bernstein_apply,bernstein.z,psiCM_apply,ContinuousMap.coe_mk,specSq,smul_eq_mul,coeff]
  rw [←pow_mul]
  ring

lemma cfc_bern (S:Op H) (hS:IsSelfAdjoint S) (hn:‖S‖≤1) (n:ℕ):
    cfcHom hS ((bernsteinApproximation n psiCM).comp (specSq S hS hn)) = bernOp n S:=by
  rw [spec_bern_eq]
  unfold bernReal bernOp bernTerm
  rw [map_sum]
  apply sum_congr rfl
  intro j hj
  simp [map_smul,map_mul,map_pow,map_sub,idSpec,cfcHom_id hS]

def psiOp (S:Op H) (hS:IsSelfAdjoint S) (hn:‖S‖≤1):Op H:=cfcHom hS (psiCM.comp (specSq S hS hn))
lemma bern_converges_S (S:Op H) (hS:IsSelfAdjoint S) (hn:‖S‖≤1):
    Tendsto (fun m:ℕ=>bernOp (2*m) S) atTop (𝓝 (psiOp S hS hn)):=by
  have H0:=bernsteinApproximation_uniform psiCM
  have H2:Tendsto (fun m:ℕ=>2*m) atTop atTop:=by
    apply tendsto_atTop_atTop.mpr; intro b; exact ⟨b,fun m hm=>by omega⟩
  have H3: Tendsto (fun m:ℕ=>bernsteinApproximation (2*m) psiCM) atTop (𝓝 psiCM):=H0.comp H2
  have H4:=((ContinuousMap.continuous_precomp (specSq S hS hn)).tendsto psiCM).comp H3
  have H5:=((cfcHom_continuous hS).tendsto (psiCM.comp (specSq S hS hn))).comp H4
  simpa only [Function.comp_def,cfc_bern,psiOp] using H5

lemma psiOp_ne_zero [Nontrivial H] (S:Op H) (hS:IsSelfAdjoint S) (hn:‖S‖=1):
    psiOp S hS hn.le≠0:=by
  intro hz
  have H:=IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜:=ℝ) S hS
  obtain ⟨x,hx,hxnorm⟩:=H.1
  have Hx:(x:ℝ)^2=1:=by change ‖x‖=‖S‖ at hxnorm; rw [Real.norm_eq_abs,hn] at hxnorm; rw [←sq_abs,hxnorm]; norm_num
  have hF:(psiCM.comp (specSq S hS hn.le))=(0:C(spectrum ℝ S,ℝ)):=by
    apply (isometry_cfcHom S hS).injective
    simpa [psiOp] using hz
  have hval:=congrArg (fun f:C(spectrum ℝ S,ℝ)=>f ⟨x,hx⟩) hF
  change psi (x^2)=0 at hval
  rw [Hx] at hval; unfold psi at hval; norm_num at hval

-- Exact closed-intertwining obstruction. Normalize S rather than T so the
-- same fixed Bernstein cutoff at 1/2 suffices; no real-power estimates.
theorem closed_intertwining_obstruction {X:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (G:DenseGraph X H) {T:Op X} {S:Op H} (hT:PowerDecay T) (hS:IsSelfAdjoint S)
    (h:G.intertwines T S):T=0 ∧ S=0:=by
  rcases subsingleton_or_nontrivial X with hsX|hnX
  · haveI:=hsX
    have he:T=0:=Subsingleton.elim _ _
    exact ⟨he,G.zero_source (he ▸ h)⟩
  haveI:=hnX
  by_cases hs:S=0
  · exact ⟨G.zero_target (hs ▸ h),hs⟩
  haveI : Nontrivial H := by
    rcases subsingleton_or_nontrivial H with hs'|hn
    · haveI:=hs'; exact False.elim (hs (Subsingleton.elim _ _))
    · exact hn
  let c:ℝ:=‖S‖⁻¹
  have hc:0<c:= inv_pos.mpr (norm_pos_iff.mpr hs)
  let T':Op X:=(c:ℂ)•T
  let S':Op H:=(c:ℂ)•S
  have hSn:‖S'‖=1:=by
    unfold S' c; rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs)]
  have hs':IsSelfAdjoint S':=by
    unfold S'; exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) hS
  have h':G.intertwines T' S':=DenseGraph.smul h (c:ℂ)
  have hdec:=bern_decay T' (powerDecay_smul hT (c:ℂ))
  have hlim:=bern_converges_S S' hs' hSn.le
  have hp:G.intertwines 0 (psiOp S' hs' hSn.le):=DenseGraph.limit (fun n=>bern_intertwines h' _) hdec hlim
  exact False.elim (psiOp_ne_zero S' hs' hSn (G.zero_source hp))

end Barnes

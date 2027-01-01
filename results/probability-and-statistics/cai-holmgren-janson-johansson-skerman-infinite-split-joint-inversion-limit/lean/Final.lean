import MgfLimit

noncomputable section
open Filter Finset Set Real MeasureTheory
open scoped BigOperators Topology ENNReal InnerProductSpace
namespace SplitLimit

def D (a:ℝ) (r:RootSpace):ℝ:= -gamma a * entropy (V r)
def tripleToll (a:ℝ) (r:RootSpace):E 3:=vec3 (U r+D a r/2) (U r-1/2) (1+D a r)
def normalizedTriple (a:ℝ) (n:ℕ):Measure (E 3):=Measure.map (rawTriple a n) (rawPA a n)

lemma tripleToll_eq (a:ℝ):(fun r=>tripleCLM (B a r))=tripleToll a:=by
  funext r; rw [tripleCLM_apply]; unfold tripleToll B tripleMap D
  ext i; fin_cases i <;> simp [vec2,vec3,PiLp.toLp_apply] <;> ring

lemma triple_actual (tf:TreeFacts) (lf:L2Facts) {a:ℝ} (ha:admissible a) {P:ℕ→Law 2} (hP:∀ n,(P n).μ=normalizedPA a n) (n:ℕ):
    (linearLaw lf tripleCLM (P n)).μ=normalizedTriple a n:=by
  rw [linearLaw_eq,hP]; unfold normalizedPA normalizedTriple
  rw [Measure.map_map tripleCLM.continuous.measurable (measurable_centeredMap a n)]
  congr 1; funext x; exact (triple_exact (tf.symmetry a ha n) x)

-- Full original (X,Y,W) joint theorem with fresh-independent-label
-- PA measures, not just a recurrence for abstract variables.
structure JointConclusion (a:ℝ) (R:RootData a) (P:ℕ→Law 3) (Z:Law 3):Prop where
  actual : ∀ n,(P n).μ=normalizedTriple a n
  fixed : AffineRep R.μ V (tripleToll a) (fun _=>Z) (fun _ _=>0) Z
  unique : ∀ Z':Law 3,AffineRep R.μ V (tripleToll a) (fun _=>Z') (fun _ _=>0) Z'→Z'=Z
  conv : Tendsto (fun n=>w2 (P n) Z) atTop (𝓝 0)
  local_mgf : ∃ ε:ℝ,0<ε ∧ ∀ t:E 3,‖t‖≤ε→(∀ n,mgfOK (P n) t) ∧ mgfOK Z t ∧
    Tendsto (fun n=>mgf (P n) t) atTop (𝓝 (mgf Z t))

theorem joint_inversion_limit (tf:TreeFacts) (of:ObservationFacts) (pf:ProductFacts) (lf:L2Facts) (wf:WassersteinFacts) (ban:BanachPrior) (vit:VitaliPrior)
    (fm:FiniteMGFPrior) (we:WeakExpectationPrior) (root:RootPrior) {a:ℝ} (ha:admissible a):
    ∃ (R:RootData a) (P:ℕ→Law 3) (Z:Law 3),JointConclusion a R P Z:=by
  obtain ⟨R⟩:=root a ha
  obtain ⟨P,Q,H⟩:=pair_conclusion tf of pf lf wf ban vit ha R
  let Z:=linearLaw lf tripleCLM Q
  let P3:=fun n=>linearLaw lf tripleCLM (P n)
  have hZ:AffineRep R.μ V (tripleToll a) (fun _=>Z) (fun _ _=>0) Z:=by
    have H0:=linear_affine lf pf tripleCLM R.prob (coeff_V R) H.toll_l2.1 (fun _=>measurable_const)
      (second_nonneg Z) (fun _=>le_rfl) H.fixed
    rwa [tripleToll_eq] at H0
  have hb:L2OK R.μ (tripleToll a):=by rw [←tripleToll_eq]; exact linear_ok tripleCLM H.toll_l2.1
  have hbc:(∫ r,tripleToll a r ∂R.μ)=0:=by
    rw [←tripleToll_eq,tripleCLM.integral_comp_comm (int_of_L2 H.toll_l2.1),H.limit_center,map_zero]
  obtain ⟨Z0,hZ0,huniq⟩:=fixed_law pf lf wf ban ha R hb hbc
  have huniqZ (Z':Law 3) (h:AffineRep R.μ V (tripleToll a) (fun _=>Z') (fun _ _=>0) Z'):Z'=Z:=(huniq Z' h).trans (huniq Z hZ).symm
  have hconv:Tendsto (fun n=>w2 (P3 n) Z) atTop (𝓝 0):=by
    apply squeeze_zero' (Eventually.of_forall (fun n=>wf.nonneg 3 _ _))
      (Eventually.of_forall (fun n=>linear_w2 pf lf wf tripleCLM (P n) Q))
    simpa using H.conv.const_mul ‖tripleCLM‖
  refine ⟨R,P3,Z,fun n=>triple_actual tf lf ha H.actual n,hZ,huniqZ,hconv,?_⟩
  obtain ⟨K,ε,hK,hε,hbound⟩:=uniform_mgf tf of fm ha R H
  let ζ:=ε/(2*(‖tripleCLM‖+1))
  have hζ:0<ζ:=by unfold ζ; positivity
  refine ⟨ζ,hζ,?_⟩
  intro t ht
  let u:=ContinuousLinearMap.adjoint tripleCLM t
  have hu:‖u‖≤ε/2:=by
    calc
      _ ≤ ‖ContinuousLinearMap.adjoint tripleCLM‖*‖t‖ := (ContinuousLinearMap.adjoint tripleCLM).le_opNorm t
      _ = ‖tripleCLM‖*‖t‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖tripleCLM‖*ζ := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
      _ ≤ (‖tripleCLM‖+1)*ζ := by nlinarith [mul_nonneg hζ.le (show 0≤(1:ℝ) by norm_num)]
      _ = ε/2 := by unfold ζ; field_simp [show ‖tripleCLM‖+1≠0 by positivity]
  obtain ⟨hQ,hlim⟩:=mgf_converges wf we H.conv hbound u hu
  have hn (n:ℕ):mgfOK (P n) u:=(hbound n u (hu.trans (by linarith))).1
  have hm (n:ℕ):mgfOK (P3 n) t ∧ mgf (P3 n) t=mgf (P n) u:=linear_mgf lf tripleCLM (P n) t (hn n)
  have hZmgf:mgfOK Z t ∧ mgf Z t=mgf Q u:=linear_mgf lf tripleCLM Q t hQ
  exact ⟨fun n=>(hm n).1,hZmgf.1,by simp_rw [fun n=>(hm n).2,hZmgf.2]; exact hlim⟩

end SplitLimit

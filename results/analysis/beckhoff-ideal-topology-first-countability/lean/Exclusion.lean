import Oblique
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set
namespace Beckhoff
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
theorem excluded_compact (q : QData B H) (hw : WeakSubseq H) {U : Set (Id B)}
    (hU : @IsOpen _ (tauInf B) U) (hb : base q∈U) : IsCompact (Excluded q U) := by
  apply IsSeqCompact.isCompact
  intro u hu
  obtain ⟨v,hv,f,hf,hwf⟩ := hw u
  by_cases he : ‖v‖=1
  · let vv : Sphere H := ⟨v,he⟩
    have ht : Tendsto (u ∘ f) atTop (𝓝 vv) := weak_unit_strong (u ∘ f) vv (hwf v)
    exact ⟨vv,(excluded_closed q hU).mem_of_tendsto ht (Eventually.of_forall (fun n => hu (f n))),f,hf,ht⟩
  · have hlt : ‖v‖<1 := lt_of_le_of_ne hv he
    have ht := oblique_kernels_converge q (u ∘ f) v hlt hwf
    letI : TopologicalSpace (Id B) := tauInf B
    have hev : ∀ᶠ n in atTop, line q (u (f n))∈U := ht.eventually (hU.mem_nhds hb)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hev
    exact False.elim (hu (f N) (hN N le_rfl))
theorem excluded_compactC (q : QData B H) (hw : WeakSubseq H) {U : Set (Id B)}
    (hU : @IsOpen _ (tauC B) U) (hb : base q∈U) : IsCompact (Excluded q U) :=
  excluded_compact q hw (tauC_openInf U hU) hb
/-- A compact phase-invariant family is exactly an excluded family for both
topologies on the square-zero model. -/
theorem excluded_converse (E : Set (Sphere H)) (hE : IsCompact E)
    (hphase : ∀ v w : Sphere H, v∈E → (∃ c:ℂ, w.val=c • v.val) → w∈E) :
    ∃ U : Set (Id (A H)), @IsOpen _ (tauC (A H)) U ∧ @IsOpen _ (tauInf (A H)) U ∧
      base (idQ H)∈U ∧ Excluded (idQ H) U=E := by
  let C := (fun v : Sphere H => make 0 v.val) '' E
  have hc : IsCompact C := hE.image (make_cont.comp (continuous_const.prodMk continuous_subtype_val))
  refine ⟨avoid C,avoid_openC hc,avoid_openInf hc,?_,?_⟩
  · rw [base_idQ]
    apply Set.disjoint_left.mpr
    intro a ha hc'
    obtain ⟨v,hv,he⟩ := hc'
    have h := (zeroId_mem a).mp ha
    rw [h] at he
    have h0 := congrArg vec he
    simp at h0
    have hn := v.2
    rw [h0,norm_zero] at hn
    norm_num at hn
  · ext v
    change ¬ Disjoint (line (idQ H) v).val C ↔ v∈E
    rw [Set.not_disjoint_iff]
    constructor
    · rintro ⟨a,ha,w,hw,he⟩
      rw [← he,line_mem] at ha
      change 0=0 ∧ ∃ c:ℂ, w.val=c • v.val at ha
      obtain ⟨_,c,hc⟩ := ha
      have hcn : c≠0 := by
        intro hz
        rw [hz,zero_smul] at hc
        have hn := w.2
        rw [hc,norm_zero] at hn
        norm_num at hn
      exact hphase w v hw ⟨c⁻¹,by rw [hc,smul_smul,inv_mul_cancel₀ hcn,one_smul]⟩
    · intro hv
      refine ⟨make 0 v.val,?_,v,hv,rfl⟩
      rw [line_mem]
      exact ⟨rfl,1,by simp [idQ]⟩
end
end Beckhoff

import Affine
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set TopologicalSpace
namespace Beckhoff
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
def SPinclusion {k m : ℕ} (h : k≤m) (p : S B k) : S B m :=
  ⟨p.val,p.2.1,fun a => (p.2.2 a).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right h 1) (norm_nonneg _))⟩
theorem SPinclusion_cont {k m : ℕ} (h : k≤m) : Continuous (SPinclusion (B:=B) h) :=
  continuous_subtype_val.subtype_mk _
theorem tauK_decreasing {k m : ℕ} (h : k≤m) (U : Set (Id B))
    (hU : @IsOpen _ (tauK B m) U) : @IsOpen _ (tauK B k) U := by
  change IsOpen ((@kerS B _ _ k) ⁻¹' U)
  change IsOpen ((@kerS B _ _ m) ⁻¹' U) at hU
  have he : (@kerS B _ _ k) ⁻¹' U = SPinclusion h ⁻¹' ((@kerS B _ _ m) ⁻¹' U) := rfl
  rw [he]
  exact hU.preimage (SPinclusion_cont h)
theorem no_countable_at_Inf (q : QData B H) [CompleteSpace H]
    (hd : ¬FiniteDimensional ℂ H) (hw : WeakSubseq H) :
    ¬ (@nhds _ (tauInf B) (base q)).IsCountablyGenerated := by
  letI : TopologicalSpace (Id B) := tauInf B
  intro hc
  haveI : (𝓝 (base q)).IsCountablyGenerated := hc
  exact no_countable_Inf q hd hw inferInstance
theorem no_countable_at_C (q : QData B H) [CompleteSpace H]
    (hd : ¬FiniteDimensional ℂ H) (hw : WeakSubseq H) :
    ¬ (@nhds _ (tauC B) (base q)).IsCountablyGenerated := by
  letI : TopologicalSpace (Id B) := tauC B
  intro hc
  haveI : (𝓝 (base q)).IsCountablyGenerated := hc
  exact no_countable_C q hd hw inferInstance
theorem quotient_trace_converse (q : QData B H) (s : A H→L[ℂ]B)
    (hs : Function.RightInverse s q.π)
    (E : Set (Sphere H)) (hE : IsCompact E)
    (hphase : ∀ v w : Sphere H, v∈E → (∃ c:ℂ, w.val=c • v.val) → w∈E) :
    ∃ U : Set (Id B), @IsOpen _ (tauC B) U ∧ @IsOpen _ (tauInf B) U ∧
      base q∈U ∧ Excluded q U=E := by
  let C := (fun v : Sphere H => s (make 0 v.val)) '' E
  have hc : IsCompact C := hE.image (s.continuous.comp
    (make_cont.comp (continuous_const.prodMk continuous_subtype_val)))
  refine ⟨avoid C,avoid_openC hc,avoid_openInf hc,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro a ha hc'
    obtain ⟨v,hv,rfl⟩ := hc'
    rw [base_mem,hs] at ha
    have hh := congrArg vec ha
    simp at hh
    have hn := v.2
    rw [hh,norm_zero] at hn
    norm_num at hn
  · ext v
    change ¬ Disjoint (line q v).val C ↔ v∈E
    rw [Set.not_disjoint_iff]
    constructor
    · rintro ⟨a,ha,w,hw,rfl⟩
      rw [line_mem,hs] at ha
      obtain ⟨_,c,hc⟩ := ha
      rw [vec_make] at hc
      have hcn : c≠0 := by
        intro hz
        rw [hz,zero_smul] at hc
        have hn := w.2
        rw [hc,norm_zero] at hn
        norm_num at hn
      exact hphase w v hw ⟨c⁻¹,by rw [hc,smul_smul,inv_mul_cancel₀ hcn,one_smul]⟩
    · intro hv
      refine ⟨s (make 0 v.val),?_,v,hv,rfl⟩
      rw [line_mem,hs]
      exact ⟨rfl,1,by simp⟩
end
end Beckhoff

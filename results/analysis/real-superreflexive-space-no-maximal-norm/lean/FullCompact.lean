import KnownFacts

noncomputable section
namespace MaximalNorm

universe u
open Topology Set

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma finRank_strictlySingular (T : Op V) (hT : FinRank T) : StrictSingular T := by
  intro U hU hInf c hc
  let f : U →ₗ[ℝ] T.toLinearMap.range := T.toLinearMap.rangeRestrict.comp U.subtype
  haveI : FiniteDimensional ℝ T.toLinearMap.range := hT
  have hnon : ¬Function.Injective f := fun h => hInf (FiniteDimensional.of_injective f h)
  have hex : ∃ x y : U, f x = f y ∧ x ≠ y := by
    by_contra! h
    exact hnon (fun x y hxy => h x y hxy)
  obtain ⟨x,y,hxy,hne⟩ := hex
  let z : U := x-y
  have hzne : (z:V) ≠ 0 := by
    intro hz
    apply hne
    apply Subtype.ext
    exact sub_eq_zero.mp hz
  have hTz : T (z:V)=0 := by
    have hh : T (x:V)=T (y:V) := congrArg Subtype.val hxy
    simp [z,hh]
  exact ⟨z,z.property,hzne,by rw [hTz,norm_zero]; exact mul_pos hc (norm_pos_iff.mpr hzne)⟩

lemma displacement_finRank {N : Subgroup (G V)} (s : CanonicalSplit N)
    (hH : ∀ g : G V, ∀ x∈s.H, isoVal referenceNorm g x∈s.H) (g : G V)
    (hr : FinRank (isoVal referenceNorm (restrictHom s.H hH g) - 1)) :
    FinRank (isoVal referenceNorm g - 1) := by
  let T := isoVal referenceNorm g-1
  let R := isoVal referenceNorm (restrictHom s.H hH g)-1
  let F' := (T.toLinearMap.comp s.F.subtype).range
  let H' := R.toLinearMap.range.map s.H.subtype
  haveI : FiniteDimensional ℝ s.F := s.finF
  haveI : FiniteDimensional ℝ F' := inferInstance
  haveI : FiniteDimensional ℝ R.toLinearMap.range := hr
  haveI : FiniteDimensional ℝ H' := inferInstance
  have hsub : T.toLinearMap.range ≤ F' ⊔ H' := by
    rintro y ⟨x,rfl⟩
    have h1 : T (s.pF x:V) ∈ F' := ⟨s.pF x,rfl⟩
    have h2 : T (s.pH x:V) ∈ H' := by
      refine ⟨R (s.pH x),⟨s.pH x,rfl⟩,?_⟩
      rfl
    change T x ∈ F' ⊔ H'
    rw [← s.sum x,map_add]
    exact Submodule.add_mem_sup h1 h2
  exact FiniteDimensional.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective _)

theorem reference_group_compact [CompleteSpace V] (laws : StandardLaws.{u})
    (hyp : RealHyp V) : IsCompact (Isometries (referenceNorm : EqNorm V)) := by
  obtain ⟨f⟩ := laws.base V hyp
  have hsep := isometry_norm_separable f.d f.hFred f.hFSB f.hAFsep
  obtain ⟨s⟩ := canonical_kernel_split f.d f.hAuto hsep f.hFRFin hyp.noUnc f.hSplit hyp.hi hyp.noBasis f.hBasis
  let hF := kernel_F_invariant f.d s
  let hH := kernel_H_invariant f.d s
  let r := restrictHom s.H hH
  let L : Subgroup (G s.H) := r.range
  have hLClosed : IsClosed (L : Set (G s.H)) := restriction_range_closed s hF hH
  have emb : IsClosedEmbedding (Subtype.val : L → G s.H) := IsClosedEmbedding.subtypeVal hLClosed
  letI : CompleteSpace s.H := s.closedH.completeSpace_coe
  have hypH := laws.finiteCodim V hyp s.F s.H (canonical_compl s) s.finF s.closedH
  obtain ⟨fH⟩ := laws.base s.H hypH
  let φ : L →* UQuat := (quaternionRep fH.d).comp L.subtype
  have hφcont : Continuous φ := (quaternionRep_continuous fH.d).comp continuous_subtype_val
  have hker (a : L) (ha : φ a=1) : a=1 := by
    obtain ⟨g,hg⟩ := a.property
    have hq : realVal fH.d (r g)=1 := by
      rw [hg]
      exact congrArg quatVal ha
    have hfin := kernel_finite_rank fH.d fH.hFRFin hypH.noUnc (r g) hq
    have hfin' := displacement_finRank s hH g hfin
    have hss := finRank_strictlySingular _ hfin'
    have hq' := (f.d.realQ.ker_eq _).2 hss
    rw [map_sub,map_one,sub_eq_zero,← realVal_eq] at hq'
    have hN := (kernelN_eq f.d g).2 hq'
    have hgfix (x : s.H) : isoVal referenceNorm g x = x :=
      (s.fixed x).1 x.property g hN
    apply Subtype.ext
    rw [← hg]
    apply Subtype.ext; apply Units.ext
    ext x
    exact hgfix x
  have hφinj : Function.Injective φ := by
    intro a b h
    have hk : φ (a*b⁻¹)=1 := by rw [map_mul,map_inv,h,mul_inv_cancel]
    have hk' := hker _ hk
    calc a = (a*b⁻¹)*b := by group
         _ = b := by rw [hk',one_mul]
  have hcycG := isometry_cyclic_compact fH.d fH.hFred fH.hBoundary
    fH.hFRSpec fH.hNoUncZ fH.hCircle fH.hFSZ
  have hcyc : cyclic_compact L := by
    intro x
    let K := closure (Set.range fun n : ℤ => (x.val:G s.H)^n)
    have hK : IsCompact K := hcycG x.val
    apply (emb.isCompact_preimage hK).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_closure.preimage continuous_subtype_val)
    rintro y ⟨n,rfl⟩
    exact subset_closure ⟨n,rfl⟩
  have hA : AbelianCompacts L := by
    intro A hAClosed hAComm
    let A' : Subgroup (G s.H) := A.map L.subtype
    have hAc : IsClosed (A' : Set (G s.H)) := emb.isClosedMap _ hAClosed
    have hAcmt : ∀ a∈A',∀ b∈A',a*b=b*a := by
      rintro a ⟨x,hx,rfl⟩ b ⟨y,hy,rfl⟩
      exact congrArg Subtype.val (hAComm x hx y hy)
    have hAinj : Set.InjOn (realVal fH.d) (A' : Set (G s.H)) := by
      rintro a ⟨x,hx,rfl⟩ b ⟨y,hy,rfl⟩ hab
      exact congrArg Subtype.val (hφinj (quatVal_injective hab))
    have hcompact := abelian_subgroup_compact laws hypH fH A' hAc hAcmt hAinj
    exact emb.isEmbedding.isCompact_iff.2 hcompact
  have hcL : IsCompact (univ : Set L) :=
    quaternion_compact_criterion φ hφinj hφcont laws.torus laws.torsion hcyc hA
  have hcr : IsCompact (Set.range r) := by
    have hh := hcL.image (continuous_subtype_val : Continuous (Subtype.val : L → G s.H))
    rw [Set.image_univ,Subtype.range_coe] at hh
    exact hh
  have hg : IsCompact (univ : Set (G V)) := compact_from_restriction s hF hH hcr
  rw [isometries_eq_range]
  simpa [Set.image_univ] using hg.image (isoVal_continuous referenceNorm)

theorem reference_not_maximal [CompleteSpace V] (laws : StandardLaws.{u})
    (hyp : RealHyp V) :
    ∃ r : EqNorm V, Isometries (referenceNorm : EqNorm V) ⊂ Isometries r := by
  have hc := reference_group_compact laws hyp
  exact compact_not_maximal referenceNorm hc hyp.infDim
    (laws.finiteInvariant V _ hc) (laws.haar V _ hc)

theorem reference_not_almost_transitive [CompleteSpace V] (laws : StandardLaws.{u})
    (hyp : RealHyp V) : ¬ IsAlmostTransitive (referenceNorm : EqNorm V) :=
  compact_not_almost_transitive referenceNorm (reference_group_compact laws hyp) hyp.infDim

end MaximalNorm


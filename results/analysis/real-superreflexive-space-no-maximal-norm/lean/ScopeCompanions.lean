import Witness
import Mathlib.GroupTheory.Index

noncomputable section
namespace MaximalNorm

open Topology Set
open scoped Quaternion Pointwise

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

lemma spectral_projector_scalar (T : COp Z) (D : SpectralDecomposition T)
    (a : ℂ) (ha : a ∈ D.roots) :
    T * D.proj a = a • D.proj a := by
  calc
    T * D.proj a = (∑ z ∈ D.roots, z • D.proj z) * D.proj a :=
      congrArg (fun x : COp Z => x * D.proj a) D.sum_b.symm
    _ = _ := by
      rw [Finset.sum_mul,Finset.sum_eq_single a]
      · rw [smul_mul_assoc,D.idem]
      · intro b hb hne
        rw [smul_mul_assoc,D.orthogonal b a hne,smul_zero]
      · exact fun h => False.elim (h ha)

lemma spectral_projector_range_scalar (T : COp Z) (D : SpectralDecomposition T)
    (a : ℂ) (ha : a ∈ D.roots) (x : Z) (hx : x ∈ (D.proj a).toLinearMap.range) :
    T x=a•x := by
  obtain ⟨y,rfl⟩ := hx
  exact congrArg (fun S : COp Z => S y) (spectral_projector_scalar T D a ha)

lemma spectral_projector_finite (T : COp Z) (D : SpectralDecomposition T)
    (a : ℂ) (ha : a ∈ D.roots)
    (h : FiniteDimensional ℂ (T-a•(1:COp Z)).toLinearMap.ker) :
    FinRankK (D.proj a) := by
  haveI : FiniteDimensional ℂ (T-a•(1:COp Z)).toLinearMap.ker := h
  have hsub : (D.proj a).toLinearMap.range ≤ (T-a•(1:COp Z)).toLinearMap.ker := by
    intro x hx
    change T x-a•x=0
    rw [spectral_projector_range_scalar T D a ha x hx,sub_self]
  exact FiniteDimensional.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_strong_topology_both_continuous (hAuto : AutomaticContinuityLaw E)
    (hSep : TopologicalSpace.IsSeparable (Isometries (referenceNorm : EqNorm E))) :
    (@Continuous (G E) (G E) (strongTopology E) inferInstance id) ∧
    (@Continuous (G E) (G E) inferInstance (strongTopology E) id) := by
  refine ⟨hAuto hSep,?_⟩
  apply continuous_induced_rng.2
  exact continuous_pi (fun x => (continuous_evalOp x).comp (isoVal_continuous referenceNorm))

section Dichotomy
variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]

lemma index_le_two_of_cosets (A : Subgroup L) (a : L)
    (h : ∀ x : L, x∈A ∨ a⁻¹*x∈A) :
    Finite (L ⧸ A) ∧ A.index ≤ 2 := by
  let f : Fin 2 → L ⧸ A := fun i => if i=0 then (QuotientGroup.mk (s:=A) 1) else QuotientGroup.mk a
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    rcases h y with hy|hy
    · refine ⟨0,?_⟩
      change QuotientGroup.mk (s:=A) 1 = QuotientGroup.mk y
      apply QuotientGroup.eq.2
      simpa using hy
    · refine ⟨1,?_⟩
      have hh : (1:Fin 2) ≠ 0 := by decide
      simpa [f,hh] using (QuotientGroup.eq.2 hy : QuotientGroup.mk (s:=A) a=QuotientGroup.mk y)
  exact ⟨Finite.of_surjective f hf, by
    rw [Subgroup.index_eq_card]
    simpa using Nat.card_le_card_of_surjective f hf⟩

lemma axis_virtual_abelian (f : L →* UQuat) (hf : Function.Injective f)
    (hfc : Continuous f) (hg : TorusGeometry)
    (u : UQuat) (hu : Noncentral u) (haxis : ∀ x : L, Axis u (f x)) :
    ∃ A : Subgroup L, IsClosed (A : Set L) ∧
      (∀ a∈A,∀ b∈A,a*b=b*a) ∧ Finite (L ⧸ A) ∧ A.index ≤ 2 := by
  let A := torusPreimage f u
  refine ⟨A,isClosed_eq (hfc.mul continuous_const) (continuous_const.mul hfc),?_,?_⟩
  · intro a ha b hb
    apply hf
    rw [map_mul,map_mul]
    exact hg.commute u hu (f a) ha (f b) hb
  · by_cases h : ∀ x : L, x∈A
    · exact index_le_two_of_cosets A 1 (fun x => Or.inl (h x))
    · push_neg at h
      obtain ⟨a,ha⟩ := h
      have har : f a*u*(f a)⁻¹=u⁻¹ := by
        rcases haxis a with h1|h2
        · exact False.elim (ha ((axis_commute_iff u (f a)).1 h1))
        · exact h2
      apply index_le_two_of_cosets A a
      intro b
      rcases haxis b with h1|h2
      · exact Or.inl ((axis_commute_iff u (f b)).1 h1)
      · apply Or.inr
        change f (a⁻¹*b)*u=u*f (a⁻¹*b)
        rw [map_mul,map_inv]
        exact same_reverse_commutes u _ _ har h2

theorem quaternion_group_dichotomy (f : L →* UQuat) (hf : Function.Injective f)
    (hfc : Continuous f) (hg : TorusGeometry) (ht : TorsionGeometry)
    (hcyc : cyclic_compact L) :
    IsCompact (univ : Set L) ∨ ∃ A : Subgroup L, IsClosed (A : Set L) ∧
      (∀ a∈A,∀ b∈A,a*b=b*a) ∧ Finite (L ⧸ A) ∧ A.index ≤ 2 := by
  by_cases hi : ∃ x : L, orderOf (f x)=0
  · obtain ⟨x,hx⟩ := hi
    let u := f x
    have hu := hg.infinite_noncentral u hx
    by_cases hn : ∀ y : L, Axis u (f y)
    · exact Or.inr (axis_virtual_abelian f hf hfc hg u hu hn)
    · push_neg at hn
      obtain ⟨y,hy⟩ := hn
      let K := closure (Set.range fun n : ℤ => x^n)
      let K' := K ∪ (fun t : L => y*t*y⁻¹) '' K
      have hk : IsCompact K := hcyc x
      have hk' : IsCompact K' := hk.union (hk.image ((continuous_const.mul continuous_id).mul continuous_const))
      have him : f '' K = Torus u :=
        (image_cyclic_closure f hfc x hk).trans (hg.infinite_circle u hx)
      have him' : f '' K' = Torus u ∪ (fun t : UQuat => f y*t*(f y)⁻¹) '' Torus u := by
        dsimp [K']
        rw [Set.image_union,him,← him,Set.image_image,Set.image_image]
        congr 1
        apply congrArg (fun h : L → UQuat => h '' K)
        funext z
        simp
      obtain ⟨n,hn⟩ := hg.local_product u (f y) hu hy
      left
      apply compact_lift_of_neighborhood f hf (K'^n) (compact_pow_set _ hk' n)
      rw [Set.image_pow,him']
      exact hn
  · let C : Subgroup UQuat := f.range
    have htors : ∀ u ∈ C, orderOf u ≠ 0 := by
      rintro u ⟨x,rfl⟩ h
      exact hi ⟨x,h⟩
    by_cases hfinit : Finite C
    · let g : L → C := fun x => ⟨f x,⟨x,rfl⟩⟩
      have hg' : Function.Injective g := fun x y h => hf (congrArg Subtype.val h)
      haveI : Finite L := Finite.of_injective g hg'
      exact Or.inl (Set.toFinite _ |>.isCompact)
    · obtain ⟨D,hD,hDf,hDl⟩ := ht.arbitrarily_large_finite C htors hfinit 240
      obtain ⟨u,hu,huo⟩ := ht.large_order D hDf hDl
      have huC : u ∈ C := hD hu
      right
      apply axis_virtual_abelian f hf hfc hg u (ht.large_noncentral _ huo)
      intro x
      obtain ⟨R,_,hur,hxr,hRf⟩ := ht.finite_pair C htors u huC (f x) ⟨x,rfl⟩
      exact ht.finite_axis R hRf u hur huo (f x) hxr

end Dichotomy
end MaximalNorm


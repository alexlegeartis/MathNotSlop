import GroupCore
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace MaximalNorm

open scoped Quaternion Pointwise
open Set Topology

lemma quatVal_embedding : IsEmbedding quatVal :=
  Units.isEmbedding_val₀.comp IsEmbedding.subtypeVal

lemma quatVal_range : Set.range quatVal = Metric.sphere (0:ℍ) 1 := by
  ext q; constructor
  · rintro ⟨u,rfl⟩
    simpa [Metric.mem_sphere,dist_eq_norm] using quatVal_norm u
  · intro h
    have hq : ‖q‖=1 := by simpa [Metric.mem_sphere,dist_eq_norm] using h
    have hn : q ≠ 0 := by intro hh; simp [hh] at hq
    exact ⟨⟨Units.mk0 q hn,hq⟩,rfl⟩

instance : CompactSpace UQuat := by
  apply isCompact_univ_iff.1
  apply quatVal_embedding.isCompact_iff.2
  rw [Set.image_univ,quatVal_range]
  haveI : FiniteDimensional ℝ ℍ :=
    FiniteDimensional.of_injective Quaternion.linearIsometryEquivTuple.toLinearMap
      Quaternion.linearIsometryEquivTuple.injective
  exact isCompact_sphere _ _

instance : ConnectedSpace UQuat := by
  apply connectedSpace_iff_univ.2
  refine ⟨Set.univ_nonempty,?_⟩
  apply quatVal_embedding.isInducing.isPreconnected_image.mp
  rw [Set.image_univ,quatVal_range]
  apply isPreconnected_sphere
  calc
    1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]; norm_num
    _ = Module.rank ℝ ℍ := Quaternion.linearIsometryEquivTuple.toLinearEquiv.rank_eq.symm

def Torus (u : UQuat) : Set UQuat := {v | v*u=u*v}

def Axis (u v : UQuat) : Prop :=
  v*u*v⁻¹ = u ∨ v*u*v⁻¹ = u⁻¹

def Noncentral (u : UQuat) : Prop := quatVal u ≠ (1:ℍ) ∧ quatVal u ≠ -1

/-- Classical geometry of maximal tori of Sp(1): centralizer of a noncentral
unit quaternion is its circle, and cyclic closure of an infinite-order
element is that circle. These are geometric facts in the actual UQuat,
not assumptions about the group to be proved compact. -/
structure TorusGeometry : Prop where
  commute : ∀ u, Noncentral u → ∀ v ∈ Torus u, ∀ w ∈ Torus u, v*w=w*v
  infinite_circle : ∀ u : UQuat, orderOf u = 0 →
    closure (Set.range fun n : ℤ => u^n) = Torus u
  infinite_noncentral : ∀ u : UQuat, orderOf u = 0 → Noncentral u
  /-- Local submersion for products of circles when axes differ: the three
  independent tangent directions from two nonparallel axes and conjugation
  give an identity neighborhood in a finite power of their union.
  This is the ordinary inverse-function-theorem step in Sp(1). -/
  local_product : ∀ u v : UQuat, Noncentral u → ¬Axis u v →
    ∃ n : ℕ, (1:UQuat) ∈ interior ((Torus u ∪ (fun t => v*t*v⁻¹) '' Torus u)^n)

/-- Schur's theorem for torsion linear groups, written for all abstract subgroups
of the actual unit quaternion group; and the classical finite rotation group
classification. A finite subgroup of order >240 contains an element of
order >60. Any finite subgroup containing such an element preserves its
unoriented rotation axis. The elementary counting argument of the source
note proves these classical finite-group facts. -/
structure TorsionGeometry : Prop where
  finite_pair : ∀ C : Subgroup UQuat, (∀ u ∈ C, orderOf u ≠ 0) →
    ∀ x ∈ C, ∀ y ∈ C, ∃ D : Subgroup UQuat, D ≤ C ∧ x ∈ D ∧ y ∈ D ∧ Finite D
  arbitrarily_large_finite : ∀ C : Subgroup UQuat,
    (∀ u ∈ C, orderOf u ≠ 0) → ¬Finite C →
    ∀ n : ℕ, ∃ D : Subgroup UQuat, D ≤ C ∧ Finite D ∧ n < Nat.card D
  large_order : ∀ D : Subgroup UQuat, Finite D → 240 < Nat.card D →
    ∃ u ∈ D, 60 < orderOf u
  large_noncentral : ∀ u : UQuat, 60 < orderOf u → Noncentral u
  finite_axis : ∀ D : Subgroup UQuat, Finite D → ∀ u ∈ D, 60 < orderOf u →
    ∀ v ∈ D, Axis u v

section GroupCompactness
variable {L U : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [T2Space U]

lemma compact_pow_set (K : Set L) (hK : IsCompact K) (n : ℕ) :
    IsCompact (K^n) := by
  induction n with
  | zero => simpa using isCompact_singleton (x:=(1:L))
  | succ n ih => rw [pow_succ]; exact ih.mul hK

/-- A compact lift of an identity neighborhood in a compact connected target,
under an injective homomorphism, makes the whole source compact. -/
theorem compact_lift_of_neighborhood [CompactSpace U] [ConnectedSpace U]
    (f : L →* U) (hf : Function.Injective f)
    (K : Set L) (hK : IsCompact K) (hn : (1:U) ∈ interior (f '' K)) :
    IsCompact (Set.univ : Set L) := by
  let C : Subgroup U := f.range
  have hC : (1:U) ∈ interior (C : Set U) := interior_mono (by
    rintro y ⟨x,hx,rfl⟩
    exact ⟨x,rfl⟩) hn
  have hopen := C.isOpen_of_one_mem_interior hC
  have hclosed := C.isClosed_of_isOpen hopen
  have heq : (C : Set U) = univ := IsClopen.eq_univ ⟨hclosed,hopen⟩ ⟨1,C.one_mem⟩
  have hsurj : Function.Surjective f := fun y => by
    have hh : y ∈ (C : Set U) := by rw [heq]; trivial
    exact hh
  let W (a : L) : Set U := (fun z => (f a)⁻¹ * z) ⁻¹' interior (f '' K)
  have ho : ∀ a ∈ (univ : Set L), IsOpen (W a) := fun a _ =>
    isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hcover : (univ : Set U) ⊆ ⋃ a ∈ (univ : Set L), W a := by
    intro y _
    obtain ⟨a,rfl⟩ := hsurj y
    refine mem_iUnion₂.2 ⟨a,mem_univ _,?_⟩
    change (f a)⁻¹ * f a ∈ interior (f '' K)
    simpa using hn
  obtain ⟨S,hS,hSfin,hScov⟩ := isCompact_univ.elim_finite_subcover_image ho hcover
  have hc : IsCompact (⋃ a ∈ S, (fun x : L => a*x) '' K) :=
    hSfin.isCompact_biUnion (fun a _ => hK.image (continuous_const.mul continuous_id))
  apply hc.of_isClosed_subset isClosed_univ
  intro x _
  obtain ⟨a,ha,hax⟩ := mem_iUnion₂.1 (hScov (mem_univ (f x)))
  have ht : (f a)⁻¹ * f x ∈ f '' K := interior_subset hax
  obtain ⟨k,hk,hfk⟩ := ht
  refine mem_iUnion₂.2 ⟨a,ha,k,hk,?_⟩
  apply hf
  rw [map_mul,hfk,mul_inv_cancel_left]

lemma image_cyclic_closure (f : L →* U) (hf : Continuous f) (x : L)
    (hK : IsCompact (closure (Set.range fun n : ℤ => x^n))) :
    f '' closure (Set.range fun n : ℤ => x^n) = closure (Set.range fun n : ℤ => (f x)^n) := by
  have heq : f '' (Set.range fun n : ℤ => x^n) = Set.range (fun n : ℤ => (f x)^n) := by
    ext y;constructor
    · rintro ⟨z,⟨n,rfl⟩,rfl⟩
      exact ⟨n,by rw [map_zpow]⟩
    · rintro ⟨n,rfl⟩
      exact ⟨x^n,⟨n,rfl⟩,map_zpow f x n⟩
  rw [← heq]
  apply le_antisymm
  · exact image_closure_subset_closure_image hf
  · exact ((hK.image hf).isClosed.closure_subset_iff).2 (Set.image_mono subset_closure)

end GroupCompactness

section QuaternionCriterion
variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]

def AbelianCompacts (L : Type*) [Group L] [TopologicalSpace L] : Prop :=
  ∀ A : Subgroup L, IsClosed (A : Set L) →
    (∀ a ∈ A, ∀ b ∈ A, a*b=b*a) → IsCompact (A : Set L)

def cyclic_compact (L : Type*) [Group L] [TopologicalSpace L] : Prop :=
  ∀ x : L, IsCompact (closure (Set.range fun n : ℤ => x^n))

def torusPreimage (f : L →* UQuat) (u : UQuat) : Subgroup L where
  carrier := {x | f x*u=u*f x}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change f (x*y)*u=u*f (x*y)
    rw [map_mul,mul_assoc,hy,← mul_assoc,hx,mul_assoc]
  inv_mem' := by
    intro x hx
    change f (x⁻¹)*u=u*f (x⁻¹)
    rw [map_inv]
    exact (show Commute (f x) u from hx).inv_left

lemma torus_preimage_compact (f : L →* UQuat) (hf : Function.Injective f)
    (hfc : Continuous f) (hg : TorusGeometry) (hA : AbelianCompacts L)
    (u : UQuat) (hu : Noncentral u) : IsCompact (torusPreimage f u : Set L) := by
  apply hA
  · exact isClosed_eq (hfc.mul continuous_const) (continuous_const.mul hfc)
  · intro a ha b hb
    apply hf
    rw [map_mul,map_mul]
    exact hg.commute u hu (f a) ha (f b) hb

lemma axis_commute_iff (u v : UQuat) : v*u*v⁻¹ = u ↔ v*u=u*v := by
  constructor
  · intro h
    calc v*u = (v*u*v⁻¹)*v := by group
         _ = u*v := by rw [h]
  · intro h
    rw [h]
    group

lemma same_reverse_commutes (u a b : UQuat)
    (ha : a*u*a⁻¹=u⁻¹) (hb : b*u*b⁻¹=u⁻¹) :
    (a⁻¹*b)*u = u*(a⁻¹*b) := by
  apply (axis_commute_iff u _).1
  calc
    (a⁻¹*b)*u*(a⁻¹*b)⁻¹ = a⁻¹*(b*u*b⁻¹)*a := by group
    _ = a⁻¹*u⁻¹*a := by rw [hb]
    _ = a⁻¹*(a*u*a⁻¹)*a := by rw [ha]
    _ = u := by group

theorem compact_if_axis (f : L →* UQuat) (hf : Function.Injective f)
    (hfc : Continuous f) (hg : TorusGeometry) (hA : AbelianCompacts L)
    (u : UQuat) (hu : Noncentral u) (haxis : ∀ x : L, Axis u (f x)) :
    IsCompact (univ : Set L) := by
  let A := torusPreimage f u
  have hc : IsCompact (A : Set L) := torus_preimage_compact f hf hfc hg hA u hu
  by_cases h : ∀ x : L, x ∈ A
  · have heq : (A : Set L) = univ := Set.eq_univ_of_forall h
    rwa [heq] at hc
  · push_neg at h
    obtain ⟨a,ha⟩ := h
    have har : f a*u*(f a)⁻¹=u⁻¹ := by
      rcases haxis a with h1|h2
      · exact False.elim (ha ((axis_commute_iff u (f a)).1 h1))
      · exact h2
    have hcover : (univ : Set L) ⊆ (A : Set L) ∪ (fun x => a*x) '' (A : Set L) := by
      intro b _
      rcases haxis b with h1|h2
      · exact Or.inl ((axis_commute_iff u (f b)).1 h1)
      · apply Or.inr
        refine ⟨a⁻¹*b,?_,by group⟩
        change f (a⁻¹*b)*u = u*f (a⁻¹*b)
        rw [map_mul,map_inv]
        exact same_reverse_commutes u _ _ har h2
    exact (hc.union (hc.image (continuous_const.mul continuous_id))).of_isClosed_subset isClosed_univ hcover

theorem quaternion_compact_criterion (f : L →* UQuat) (hf : Function.Injective f)
    (hfc : Continuous f) (hg : TorusGeometry) (ht : TorsionGeometry)
    (hcyc : cyclic_compact L) (hA : AbelianCompacts L) :
    IsCompact (univ : Set L) := by
  by_cases hi : ∃ x : L, orderOf (f x)=0
  · obtain ⟨x,hx⟩ := hi
    let u := f x
    have hu := hg.infinite_noncentral u hx
    by_cases hn : ∀ y : L, Axis u (f y)
    · exact compact_if_axis f hf hfc hg hA u hu hn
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
      exact Set.toFinite _ |>.isCompact
    · obtain ⟨D,hD,hDf,hDl⟩ := ht.arbitrarily_large_finite C htors hfinit 240
      obtain ⟨u,hu,huo⟩ := ht.large_order D hDf hDl
      have huC : u ∈ C := hD hu
      apply compact_if_axis f hf hfc hg hA u (ht.large_noncentral _ huo)
      intro x
      obtain ⟨R,_,hur,hxr,hRf⟩ := ht.finite_pair C htors u huC (f x) ⟨x,rfl⟩
      exact ht.finite_axis R hRf u hur huo (f x) hxr

end QuaternionCriterion
end MaximalNorm


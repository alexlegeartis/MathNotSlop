import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Perfect
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Algebra.Group.End
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
open Set
namespace ConeObstruction
variable {X : Type*} [TopologicalSpace X] {U : Set X} {f : X → ℝ}
lemma no_tripod (cf : ContinuousOn f U) (inj : InjOn f U)
    (A B C : Set X) (a b c o : X)
    (aU : A ⊆ U) (bU : B ⊆ U) (cU : C ⊆ U)
    (ca : IsPreconnected A) (cb : IsPreconnected B) (cc : IsPreconnected C)
    (oa : o ∈ A) (ob : o ∈ B) (oc : o ∈ C)
    (aa : a ∈ A) (bb : b ∈ B) (ccc : c ∈ C)
    (ab : a ∉ B) (ac : a ∉ C) (ba : b ∉ A) (bc : b ∉ C)
    (da : c ∉ A) (db : c ∉ B) : False := by
  have outside {S : Set X} {z x : X} (su : S ⊆ U) (cs : IsPreconnected S)
      (os : o ∈ S) (zs : z ∈ S) (xu : x ∈ U) (xs : x ∉ S) :
      (f x < f o ∧ f x < f z) ∨ (f o < f x ∧ f z < f x) := by
    have h := cs.image f (cf.mono su)
    have no : f x ∉ f '' S := by
      rintro ⟨y,hy,e⟩
      exact xs (inj (su hy) xu e ▸ hy)
    have h₁ := h.Icc_subset (mem_image_of_mem f os) (mem_image_of_mem f zs)
    have h₂ := h.Icc_subset (mem_image_of_mem f zs) (mem_image_of_mem f os)
    have h₃ : ¬(f o ≤ f x ∧ f x ≤ f z) := fun h' => no (h₁ h')
    have h₄ : ¬(f z ≤ f x ∧ f x ≤ f o) := fun h' => no (h₂ h')
    grind
  have h1 := outside aU ca oa aa (bU bb) ba
  have h2 := outside aU ca oa aa (cU ccc) da
  have h3 := outside bU cb ob bb (aU aa) ab
  have h4 := outside bU cb ob bb (cU ccc) db
  have h5 := outside cU cc oc ccc (aU aa) ac
  have h6 := outside cU cc oc ccc (bU bb) bc
  grind
end ConeObstruction
open Set Topology Filter
namespace ConeObstruction
abbrev Axis266 := ↥(Icc (0 : ℝ) 1)
lemma rect_side {u : Set Axis266} {x : Axis266} (hu : u ∈ 𝓝 x) :
    ∃ a b : Axis266, a < b ∧ Icc a b ⊆ u := by
  obtain ⟨a,b,hx,hn,sub⟩ := exists_Icc_mem_subset_of_mem_nhds hu
  have h : Icc a b ∈ 𝓝[≠] x := nhdsWithin_le_nhds hn
  obtain ⟨z,hz,hne⟩ := Filter.nonempty_of_mem (inter_mem h self_mem_nhdsWithin)
  refine ⟨a,b,lt_of_le_of_ne (hx.1.trans hx.2) ?_,sub⟩
  intro e
  subst b
  exact hne ((le_antisymm hz.2 hz.1).trans (le_antisymm hx.2 hx.1).symm)
lemma no_rect (U : Set (Axis266 × Axis266)) (ho : IsOpen U) (hne : U.Nonempty)
    (φ : Axis266 × Axis266 → ℝ) (cf : ContinuousOn φ U)
    (hin : InjOn φ (U ∩ {p | 0 < p.2.val})) : False := by
  obtain ⟨⟨x,y⟩,hxy⟩ := hne
  obtain ⟨u,hu,v,hv,sub⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hxy)
  obtain ⟨a,b,hab,ha⟩ := rect_side hu
  obtain ⟨c,d,hcd,hc⟩ := rect_side hv
  obtain ⟨m,ham,hmb⟩ := exists_between hab
  obtain ⟨n,hcn,hnd⟩ := exists_between hcd
  have hn : 0 < n.val := lt_of_le_of_lt c.property.1 hcn
  have h (p : Axis266 × Axis266) (hx : p.1 ∈ Icc a b) (hy : p.2 ∈ Icc n d) :
      p ∈ U ∩ {p | 0 < p.2.val} :=
    ⟨sub ⟨ha hx,hc ⟨hcn.le.trans hy.1,hy.2⟩⟩,lt_of_lt_of_le hn hy.1⟩
  refine no_tripod (U := U ∩ {p | 0 < p.2.val}) (cf.mono inter_subset_left) hin
    (Icc a m ×ˢ {n}) (Icc m b ×ˢ {n}) ({m} ×ˢ Icc n d)
    (a,n) (b,n) (m,d) (m,n) ?_ ?_ ?_
    (isPreconnected_Icc.prod isPreconnected_singleton)
    (isPreconnected_Icc.prod isPreconnected_singleton)
    (isPreconnected_singleton.prod isPreconnected_Icc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ ⟨⟨l,r⟩,hj⟩
    change j = n at hj
    subst j
    exact h (i,n) ⟨l,r.trans hmb.le⟩ ⟨le_rfl,hnd.le⟩
  · rintro ⟨i,j⟩ ⟨⟨l,r⟩,hj⟩
    change j = n at hj
    subst j
    exact h (i,n) ⟨ham.le.trans l,r⟩ ⟨le_rfl,hnd.le⟩
  · rintro ⟨i,j⟩ ⟨hi,hj⟩
    change i = m at hi
    subst i
    exact h (m,j) ⟨ham.le,hmb.le⟩ hj
  · exact ⟨⟨ham.le,le_rfl⟩,rfl⟩
  · exact ⟨⟨le_rfl,hmb.le⟩,rfl⟩
  · exact ⟨rfl,le_rfl,hnd.le⟩
  · exact ⟨⟨le_rfl,ham.le⟩,rfl⟩
  · exact ⟨⟨hmb.le,le_rfl⟩,rfl⟩
  · exact ⟨rfl,hnd.le,le_rfl⟩
  · exact fun h' => ham.not_ge h'.1.1
  · exact fun h' => ham.ne h'.1
  · exact fun h' => hmb.not_ge h'.1.2
  · exact fun h' => hmb.ne' h'.1
  · exact fun h' => hnd.ne' h'.2
  · exact fun h' => hnd.ne' h'.2
end ConeObstruction
open Set Function Topology
namespace ConeObstruction
variable {X ι : Type*} [TopologicalSpace X] [T1Space X] [Finite ι]
lemma cycleHomeo (v : ι → X) (hv : Injective v) (ho : ∀ i, IsOpen ({v i} : Set X))
    (σ : Equiv.Perm ι) : ∃ g : X ≃ₜ X, (∀ i, g (v i) = v (σ i)) ∧
      ∀ x, x ∉ range v → g x = x := by
  classical
  let e := Equiv.ofInjective v hv
  let π := e.permCongr σ
  let G : Equiv.Perm X := Equiv.Perm.ofSubtype π
  have fix (x : X) (hx : x ∉ range v) : G x = x :=
    Equiv.Perm.ofSubtype_apply_of_not_mem π hx
  have cont (f : X → X) (h : ∀ x, x ∉ range v → f x = x) : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ range v
    · obtain ⟨i,rfl⟩ := hx
      apply (continuousAt_const (y := f (v i))).congr_of_eventuallyEq
      filter_upwards [(ho i).mem_nhds (mem_singleton (v i))] with y hy
      exact congrArg f (mem_singleton_iff.mp hy)
    · apply continuousAt_id.congr_of_eventuallyEq
      filter_upwards [(finite_range v).isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact h y hy
  have inv (x : X) (hx : x ∉ range v) : G.symm x = x :=
    G.injective ((G.apply_symm_apply x).trans (fix x hx).symm)
  refine ⟨⟨G,cont G fix,cont G.symm inv⟩,?_,fix⟩
  intro i
  change Equiv.Perm.ofSubtype π (e i).val = _
  rw [Equiv.Perm.ofSubtype_apply_coe]
  change (e (σ (e.symm (e i)))).val = _
  rw [e.symm_apply_apply]
  rfl
end ConeObstruction

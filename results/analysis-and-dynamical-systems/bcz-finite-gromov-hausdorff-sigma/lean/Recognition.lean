import Universal
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.MetricSpace.Pseudo.Basic
noncomputable section
open Set Function Filter TopologicalSpace Topology
open scoped Topology ENNReal
namespace BCZ

-- The target is the actual finite-support subspace of real ℓ² with its
-- inherited norm topology, not a surrogate abstract sigma space.
local instance two_ge_one : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
def SigmaHilbert := {x : lp (fun _ : ℕ=>ℝ) (2:ℝ≥0∞) // Set.Finite {i:ℕ|x i≠0}}
instance : TopologicalSpace SigmaHilbert := inferInstanceAs (TopologicalSpace
    {x : lp (fun _ : ℕ=>ℝ) (2:ℝ≥0∞) // Set.Finite {i:ℕ|x i≠0}})

def CompactDimExhaust (X:Type) [TopologicalSpace X] : Prop :=
  ∃ K:ℕ×ℕ→Set X, (∀ i,IsCompact (K i)∧FinDimCompact (K i)) ∧ ∀ x,∃ i,x∈K i

def LocallyContractible (X:Type) [TopologicalSpace X] : Prop :=
  ∀ (x:X) (U:Set X), IsOpen U→x∈U→
    ∃ (V:Set X),IsOpen V∧x∈V∧V⊆U∧
      ∃ (H:V×Time→U),Continuous H ∧
        (∀ y,(H (y,time0):X)=y.val) ∧ (∀ y,(H (y,time1):X)=x)

def Contractible (X:Type) [TopologicalSpace X] : Prop :=
  ∃ (x:X) (H:X×Time→X),Continuous H ∧ (∀ y,H (y,time0)=y) ∧ (∀ y,H (y,time1)=x)

-- Standard metric definitions of ANR and AR via (neighbourhood)
-- retractions onto a closed embedded copy. The output maps have values
-- in X rather than its image; composing with the embedding is the
-- usual retraction.
def MetricANR (X:Type) [TopologicalSpace X] : Prop :=
  ∀ (Y:Type) [MetricSpace Y] (e:X→Y), IsEmbedding e→IsClosed (range e)→
    ∃ (U:Set Y) (_:IsOpen U) (hBU:range e⊆U),
      ∃ g:U→X,Continuous g∧∀ x:X,g ⟨e x,hBU ⟨x,rfl⟩⟩=x

def MetricAR (X:Type) [TopologicalSpace X] : Prop :=
  ∀ (Y:Type) [MetricSpace Y] (e:X→Y), IsEmbedding e→IsClosed (range e)→
    ∃ g:Y→X,Continuous g∧∀ x:X,g (e x)=x

def CoverCloseGeneral {X K I:Type} (U:I→Set X) (f g:K→X) : Prop :=
  ∀ x,∃ i,f x∈U i∧g x∈U i

def ZSetGeneral {X:Type} [TopologicalSpace X] (C:Set X) : Prop :=
  IsClosed C ∧ ∀ (I:Type) (U:I→Set X),
    (∀ i,IsOpen (U i))→(∀ x,∃ i,x∈U i)→
      ∃ g:X→X,Continuous g∧CoverCloseGeneral U id g∧Disjoint (range g) C

def StrongZGeneral {X:Type} [TopologicalSpace X] (C:Set X) : Prop :=
  IsClosed C ∧ ∀ (I:Type) (U:I→Set X),
    (∀ i,IsOpen (U i))→(∀ x,∃ i,x∈U i)→
      ∃ g:X→X,Continuous g∧CoverCloseGeneral U id g∧Disjoint (closure (range g)) C

def StrongUniversalGeneral (X:Type) [TopologicalSpace X] : Prop :=
  ∀ (K:Type) [MetricSpace K] [CompactSpace K], FinDimCompact K→
    ∀ (B:Set K),IsClosed B→∀ (f:K→X),Continuous f→
      Topology.IsEmbedding (fun x:B=>f x.val)→ZSetGeneral (f '' B)→
      ∀ (I:Type) (U:I→Set X), (∀ i,IsOpen (U i))→(∀ x,∃ i,x∈U i)→
        ∃ g:K→X,Topology.IsEmbedding g∧EqOn g f B∧CoverCloseGeneral U f g∧ZSetGeneral (range g)

-- Explicit typed established external theorems; no axioms are added.
-- For a compact metric space, finite covering dimension is equivalent to
-- embedding in a finite cube. FinDimCompact expresses exactly that
-- characterization, not the recognition theorem itself.
def HaverPrior : Prop :=
  ∀ (X:Type) [MetricSpace X],CompactDimExhaust X→LocallyContractible X→MetricANR X

def MogilskiPrior : Prop :=
  ∀ (X:Type) [MetricSpace X],SeparableSpace X→CompactDimExhaust X→MetricAR X→
    StrongUniversalGeneral X→
    (∀ C:Set X,IsCompact C→FinDimCompact C→StrongZGeneral C)→
    Nonempty (X ≃ₜ SigmaHilbert)

theorem GH_exhaust (hfd:∀ n m,FinDimCompact (stratum n m)) : CompactDimExhaust GH := by
  refine ⟨fun i=>stratum i.1 i.2,fun i=>⟨stratum_compact _ _,hfd _ _⟩,?_⟩
  intro x
  obtain ⟨n,m,hx⟩ := strata_exhaust x
  exact ⟨(n,m),hx⟩

theorem GH_separable : SeparableSpace GH := by
  have H : (univ:Set GH)=⋃ i:ℕ×ℕ,stratum i.1 i.2 := by
    ext x; constructor
    · intro _
      obtain ⟨n,m,hx⟩ := strata_exhaust x
      exact mem_iUnion.mpr ⟨(n,m),hx⟩
    · simp
  rw [← isSeparable_univ_iff,H,isSeparable_iUnion]
  exact fun i=>(stratum_compact _ _).isSeparable

theorem GH_locally_contractible : LocallyContractible GH := by
  intro x U ho hx
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨r,hr,hrε,H,hH,h0,h1⟩ := arbitrarily_small_contractible_balls x ε hε
  let V := Metric.ball x r
  have hVU : V⊆U := (Metric.ball_subset_ball hrε).trans hball
  let j := fun y:V=>(⟨y.val,hVU y.property⟩:U)
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  refine ⟨V,Metric.isOpen_ball,Metric.mem_ball_self hr,hVU,j∘H,hj.comp hH,?_ ,?_⟩
  · intro y
    have hh := congrArg Subtype.val (h0 y)
    exact hh
  · exact h1

theorem GH_contractible : Contractible GH := by
  let s := fun p:GH×Time=>(⟨1-p.2.val,sub_nonneg.mpr p.2.property.2⟩:{s:ℝ//0≤s})
  have hs : Continuous s := (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  let H := fun p:GH×Time=>ghScale (s p).val (s p).property p.1
  have hH : Continuous H := ghScale_joint.comp (continuous_fst.prodMk hs)
  refine ⟨oneGH,H,hH,?_ ,?_⟩
  · intro y
    have hh : (s (y,time0)).val=1 := by norm_num [s,time0]
    change ghScale (s (y,time0)).val _ y=y
    generalize h : s (y,time0)=v
    have hv : v.val=1 := h ▸ hh
    revert hv
    rcases v with ⟨v,hv⟩
    intro he
    change v=1 at he
    subst v
    exact ghScale_one y
  · intro y
    have hh : (s (y,time1)).val=0 := by norm_num [s,time1]
    change ghScale (s (y,time1)).val _ y=oneGH
    generalize h : s (y,time1)=v
    have hv : v.val=0 := h ▸ hh
    revert hv
    rcases v with ⟨v,hv⟩
    intro he
    change v=0 at he
    subst v
    exact ghScale_zero y

theorem GH_strongZ (C:Set GH) (hC:IsCompact C) : StrongZGeneral C :=
  ⟨hC.isClosed,compact_strongZ _ hC⟩

theorem GH_strongUniversal : StrongUniversalGeneral GH := by
  intro K _ _ hK B hB f hf he hZ I U ho hc
  have hinj : InjOn f B := by
    intro x hx y hy h
    exact congrArg Subtype.val (he.injective (show f (⟨x,hx⟩:B).val=f (⟨y,hy⟩:B).val from h))
  obtain ⟨g,hg,hginj,hgB,hclose,hstrong⟩ := relative_universality hK B hB f hf hinj U ho hc
  have hemb : Topology.IsEmbedding g := (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hg hginj hg.isClosedMap).isEmbedding
  have hz : ZSetGeneral (range g) := by
    refine ⟨(isCompact_range hg).isClosed,?_⟩
    intro J V hVo hVc
    obtain ⟨k,hk,hkclose,hdis⟩ := hstrong J V hVo hVc
    exact ⟨k,hk,hkclose,hdis.mono_left subset_closure⟩
  exact ⟨g,hemb,hgB,hclose,hz⟩

end BCZ

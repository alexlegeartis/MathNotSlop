import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.Perfect
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Logic.Function.Iterate
open Set TopologicalSpace Topology
namespace FGP
/-- Literal clopen basis. -/
def ZD (X : Type*) [TopologicalSpace X] : Prop := IsTopologicalBasis {s : Set X | IsClopen s}
def Cantor (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ CompactSpace X ∧ MetrizableSpace X ∧ ZD X ∧ PerfectSpace X
def FullOrbit {Z : Type*} (F : Z→Z) (u : ℤ→Z) : Prop := ∀ j, F (u j)=u (j+1)
def DensePowers {Z : Type*} [TopologicalSpace Z] (B : Set Z) (F : Z→Z) : Prop :=
  ∀ u : ℤ→Z, FullOrbit F u → u 0 ∉ B → ∀ m : ℕ, 0<m → Dense (Set.range fun k : ℤ => u ((m:ℤ)*k))
def ExternalOrbit {Z : Type*} (B : Set Z) (F : Z→Z) : Prop :=
  ∃ u : ℤ→Z, FullOrbit F u ∧ u 0 ∉ B
def Literal {K Z : Type*} [TopologicalSpace K] [TopologicalSpace Z]
    (f : K→K) (F : Z→Z) (i : K→Z) : Prop :=
  Continuous F ∧ IsEmbedding i ∧ (∀ x, F (i x)=i (f x)) ∧
  MapsTo F (range i) (range i) ∧ (range i)ᶜ.Nonempty ∧
  MapsTo F (range i)ᶜ (range i)ᶜ ∧ DensePowers (range i) F
def Extended {K Z : Type*} [TopologicalSpace K] [TopologicalSpace Z]
    (f : K→K) (F : Z→Z) (i : K→Z) : Prop :=
  Literal f F i ∧ IsClosed (range i) ∧ interior (range i)=∅
def ComplementHomeo {K Z : Type*} [TopologicalSpace Z] (F : Z→Z) (i : K→Z) : Prop :=
  ∃ h : ↥((range i)ᶜ) ≃ₜ ↥((range i)ᶜ), ∀ x : ↥((range i)ᶜ), (h x).val=F x.val
def Strong {K Z : Type*} [TopologicalSpace Z] (F : Z→Z) (i : K→Z) : Prop :=
  Function.Surjective F ∧ F '' range i=range i ∧ F '' (range i)ᶜ=(range i)ᶜ ∧ ComplementHomeo F i
end FGP

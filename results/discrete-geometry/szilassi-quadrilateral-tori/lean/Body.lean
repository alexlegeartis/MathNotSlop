import Combinatorial
import Mathlib.Analysis.Normed.Module.Convex

open Set Function Topology
noncomputable section
namespace Szilassi

abbrev Torus := UnitAddCircle×UnitAddCircle

-- Ordinary polyhedra in Szilassi's 1986 sense bound a solid whose
-- interior points can be connected by a finite broken line.
def PolygonallyJoined (U:Set Point) (a b:Point) : Prop :=
  Relation.ReflTransGen (fun x y=>segment ℝ x y⊆U) a b

theorem polygonal_connected {U:Set Point} (hU:IsOpen U) (hC:IsConnected U)
    {a b:Point} (ha:a∈U) (hb:b∈U) : PolygonallyJoined U a b := by
  let R : Set Point := {x|x∈U∧PolygonallyJoined U a x}
  let S : Set Point := {x|x∈U∧¬PolygonallyJoined U a x}
  have hR : IsOpen R := by
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hU x hx.1
    refine ⟨r,hr,?_⟩
    intro y hy
    have H : segment ℝ x y⊆U :=
      ((convex_ball x r).segment_subset (Metric.mem_ball_self hr) hy).trans hball
    exact ⟨hball hy,hx.2.tail H⟩
  have hS : IsOpen S := by
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hU x hx.1
    refine ⟨r,hr,?_⟩
    intro y hy
    have H : segment ℝ y x⊆U :=
      ((convex_ball x r).segment_subset hy (Metric.mem_ball_self hr)).trans hball
    exact ⟨hball hy,fun hy'=>hx.2 (hy'.tail H)⟩
  have hcov : U⊆R∪S := by
    intro x hx
    by_cases H:PolygonallyJoined U a x
    · exact Or.inl ⟨hx,H⟩
    · exact Or.inr ⟨hx,H⟩
  by_contra H
  obtain ⟨z,_,hZR,hZS⟩ := hC.2 R S hR hS hcov
    ⟨a,ha,ha,Relation.ReflTransGen.refl⟩ ⟨b,hb,hb,H⟩
  exact hZS.2 hZR.2

-- Standard connected compact topological hypersurface separation,
-- specialized only to the standard torus in three-space.  The source
-- is Braun--Dias--Venato-Santos 2025, Theorem 2.2 (Alexander duality).
def TorusSeparation : Prop :=
  ∀ f:Torus→Point,IsClosedEmbedding f→
    ∃ U V:Set Point,IsOpen U∧IsOpen V∧IsConnected U∧IsConnected V∧
      IsCompact (closure U)∧¬Bornology.IsBounded V∧Disjoint U V∧
      U∪V=(Set.range f)ᶜ∧frontier U=Set.range f∧frontier V=Set.range f

def OrdinaryBody (A:Set Point) : Prop :=
  ∃ U V:Set Point,IsOpen U∧IsOpen V∧IsConnected U∧IsConnected V∧
    IsCompact (closure U)∧¬Bornology.IsBounded V∧Disjoint U V∧
    U∪V=Aᶜ∧frontier U=A∧frontier V=A∧
    ∀ a∈U,∀ b∈U,PolygonallyJoined U a b

theorem ordinary_body_of_separation {n m:ℕ} (P:Fin n→Row) (T:Fin m→Tri n)
    (hclass:SurfaceClassification) (hc:TorusCombinatorics T)
    (hi:Function.Injective (baryMap P T)) (hsep:TorusSeparation) :
    OrdinaryBody (Set.range (baryMap P T)) := by
  obtain ⟨e⟩:=hclass n m T hc
  let f:Torus→Point := baryMap P T ∘ e.symm
  let _ : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
  have hfc:Continuous f := (continuous_baryMap P T).comp e.symm.continuous
  have hfi:Injective f := hi.comp e.symm.injective
  obtain ⟨U,V,hU,hV,hCU,hCV,hb,hnb,hd,hu,hfu,hfv⟩ :=
    hsep f (hfc.isClosedEmbedding hfi)
  have he:range f=range (baryMap P T) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨e.symm x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨e x,by simp [f]⟩
  rw [he] at hu hfu hfv
  exact ⟨U,V,hU,hV,hCU,hCV,hb,hnb,hd,hu,hfu,hfv,
    fun a ha b hb=>polygonal_connected hU hCU ha hb⟩

end Szilassi

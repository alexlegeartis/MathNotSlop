import Approx
import Integral
open Set Function MeasureTheory
namespace Tabor
noncomputable section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set X} {W : Set E}

/-- The smallest closed cone containing the generating family, as an
intersection of all closed cones containing it. -/
def generatedWedge {Z : Type*} [TopologicalSpace Z] (S : Set C(Z,ℝ)) : Set C(Z,ℝ) :=
  ⋂₀ {F | ClosedCone F ∧ S⊆F}

def sourceGenerators (g : C(K,ℝ)) (ε : ℝ) : Set C(K,ℝ) :=
  {f | ConvFun f}∪{f | ∃ d : C(K,K),SegAffine d ∧
      (∀ x y,dist (d x) (d y)≤ε*dist x y) ∧ f=g.comp d}

def rankOneGenerators (g : C(K,ℝ)) (ε : ℝ) : Set C(K,ℝ) :=
  {f | ConvFun f}∪{f | RankOneTest g ε f}

/-- Original Theorem 1 of Tabor–Tabor, for arbitrary real normed sources. -/
theorem problem1_approximation (prior : OneDimTheorem) (hK : IsCompact K)
    (hKconv : Convex ℝ K) (g : C(K,ℝ)) (hn : ¬ConvFun g) {ε : ℝ} (hε : 0<ε) :
  generatedWedge (sourceGenerators g ε)=univ := by
  apply eq_univ_of_forall
  intro f
  apply mem_sInter.mpr
  intro F hF
  have h : F=univ := original_wedge_theorem prior hK hKconv g hn ε hε F hF.1
    (fun f hf=>hF.2 (Or.inl hf)) (fun d hd hl=>hF.2 (Or.inr ⟨d,hd,hl,rfl⟩))
  rw [h]; trivial

/-- Stronger wedge with strictly small global rank-one maps. -/
theorem problem1_rankOne_approximation (prior : OneDimTheorem) (hK : IsCompact K)
    (hKconv : Convex ℝ K) (g : C(K,ℝ)) (hn : ¬ConvFun g) {ε : ℝ} (hε : 0<ε) :
  generatedWedge (rankOneGenerators g ε)=univ := by
  apply eq_univ_of_forall
  intro f
  apply mem_sInter.mpr
  intro F hF
  have h : F=univ := rankOne_cone_full prior hK hF.1
    (fun f hf=>hF.2 (Or.inl hf)) hKconv g hn ε hε (fun f hf=>hF.2 (Or.inr hf))
  rw [h]; trivial

/-- Exact ordinary global Lipschitz bound, not an additional condition on K. -/
theorem global_affine_lipschitz (L : X→L[ℝ] E) (v : E) (x y : X) :
  dist (v+L x) (v+L y)≤‖L‖*dist x y := by
  rw [dist_add_left]
  exact L.dist_le_opNorm _ _

variable [MeasurableSpace K] [BorelSpace K]

/-- Original Theorem 2 of Tabor–Tabor. A finite strict global Lipschitz
constant for the one-dimensional affine map is equivalent to lip(a)<ε.
Formal affine maps are represented by their bounded linear part and translation. -/
theorem problem1_integral (prior : OneDimTheorem) (hK : IsCompact K)
    (hKconv : Convex ℝ K) (ν μ : Measure K) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hdiff : ν≠μ) (hc : ∀ f : C(K,ℝ),ConvFun f→(∫ x,f x ∂ν)≤(∫ x,f x ∂μ))
    (hW : Convex ℝ W) (h : C(W,ℝ)) {ε : ℝ} (hε : 0<ε)
    (htest : ∀ (L : X→L[ℝ] E) (v : E),Module.finrank ℝ (LinearMap.range L.toLinearMap)=1 →
       (∃ c : ℝ, 0≤c ∧ c<ε ∧ ∀ x y,dist (v+L x) (v+L y)≤c*dist x y)→
       ∀ (m : MapsTo (fun x=>v+L x) K W),
       (∫ x,h (affineRestriction L v m x) ∂ν)≤(∫ x,h (affineRestriction L v m x) ∂μ)) :
    ConvFun h := by
  apply rankOne_integral_characterization prior hK hKconv ν μ hdiff hc hW h ε hε
  intro f hf
  obtain ⟨L,hL,hLip,v,m,rfl⟩:=hf
  exact htest L v hL ⟨‖L‖,norm_nonneg _,hLip,global_affine_lipschitz L v⟩ m

#print axioms Tabor.problem1_approximation
#print axioms Tabor.problem1_rankOne_approximation
#print axioms Tabor.rankOne_approximation
#print axioms Tabor.finite_uniform_approximation
#print axioms Tabor.finite_sup_norm_approximation
#print axioms Tabor.rankOne_integral_characterization
#print axioms Tabor.problem1_integral
#print axioms Tabor.scalar_projection_separates
#print axioms Tabor.rankOne_cone_full
#print axioms Tabor.measure_unique_continuous
#print axioms Tabor.expSpan_dense

end
end Tabor

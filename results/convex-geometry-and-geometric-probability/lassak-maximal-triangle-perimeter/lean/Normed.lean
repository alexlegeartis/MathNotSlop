import Cycles
import Sharp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
open scoped BigOperators
namespace Lassak

/-- All finite-dimensional real normed spaces are covered by a coordinate
equivalence, not just fixed Euclidean or polyhedral norms. -/
def normGauge {n:ℕ}{E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L:E ≃ₗ[ℝ] Vec n):Gauge n where
  length:=fun x=>‖L.symm x‖
  length_zero:=by rw [map_zero,norm_zero]
  length_pos:=by
    intro x hx
    apply norm_pos_iff.mpr
    intro h
    exact hx (L.symm.injective (h.trans (map_zero L.symm).symm))
  length_smul:=by
    intro t ht x
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]

lemma normGauge_symm {n:ℕ}{E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L:E ≃ₗ[ℝ] Vec n)(x:Vec n):
    (normGauge L).length (-x)=(normGauge L).length x:=by simp [normGauge]

def coords {n:ℕ}{E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E](hn:Module.finrank ℝ E=n):E ≃ₗ[ℝ] Vec n :=
  (Module.finBasisOfFinrankEq ℝ E hn).equivFun

/-- Intrinsic vertex tuple in an arbitrary normed vector space. The
coordinate determinant is n! times the simplex volume measured in this
linear coordinate system. Positive fixed coordinate change factors
cancel in comparisons. -/
def MaximalInNorm {n:ℕ}{E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L:E ≃ₗ[ℝ] Vec n)(v:Ix n→E):Prop :=
  (∀ i,‖v i‖≤1)∧∀ w:Ix n→E,(∀ i,‖w i‖≤1)→volumeDet (L ∘ w)≤volumeDet (L ∘ v)

lemma maximal_norm_iff {n:ℕ}{E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L:E ≃ₗ[ℝ] Vec n)(v:Ix n→E):
    MaximalInNorm L v ↔ Maximal (normGauge L) (L ∘ v):=by
  constructor
  · intro hv
    refine ⟨?_,?_⟩
    · intro i
      simpa [normGauge,Function.comp_def] using hv.1 i
    · intro w hw
      have hw':∀ i,‖(L.symm ∘ w) i‖≤1:=hw
      have H:=hv.2 (L.symm ∘ w) hw'
      have E:L ∘ (L.symm ∘ w)=w:=by funext i; simp
      rwa [E] at H
  · intro hv
    refine ⟨?_,?_⟩
    · intro i
      simpa [normGauge,Function.comp_def] using hv.1 i
    · intro w hw
      exact hv.2 (L ∘ w) (fun i=>by simpa [normGauge,Function.comp_def] using hw i)

def normPerimeter {n:ℕ}{E:Type*} [NormedAddCommGroup E](v:Ix n→E):ℝ:=
  ∑ i,‖v i-v (prev i)‖

lemma norm_perimeter_coords {n:ℕ}{E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L:E ≃ₗ[ℝ] Vec n)(v:Ix n→E):
    perimeter (normGauge L) (L ∘ v)=normPerimeter v:=by
  simp [perimeter,normPerimeter,ell,edge,normGauge,Function.comp_def,map_sub]

def normTotalEdges {n:ℕ}{E:Type*} [NormedAddCommGroup E](v:Ix n→E):ℝ:=
  ∑ i,∑ j,if i<j then ‖v i-v j‖ else 0

lemma norm_total_coords {n:ℕ}{E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L:E ≃ₗ[ℝ] Vec n)(v:Ix n→E):
    totalEdges (normGauge L) (L ∘ v)=normTotalEdges v:=by
  simp [totalEdges,normTotalEdges,undirectedSum,normGauge,Function.comp_def,map_sub]

/-- Every maximum-area triangle of every two-dimensional real normed
space in its own unit disk; no selected extremizer and no regularity or
strict convexity assumption. -/
theorem arbitrary_normed_plane {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    [FiniteDimensional ℝ E](hdim:Module.finrank ℝ E=2)(v:Ix 2→E)
    (hv:MaximalInNorm (coords hdim) v):
    3*Real.sqrt 3≤normPerimeter v:=by
  rw [←norm_perimeter_coords (coords hdim) v]
  exact planar_lower ((maximal_norm_iff _ _).mp hv)

/-- Higher-dimensional companion, directly in any real normed space. -/
theorem arbitrary_normed_hamiltonian {n:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    [FiniteDimensional ℝ E](hdim:Module.finrank ℝ E=n)(hn:0<n)(v:Ix n→E)
    (hv:MaximalInNorm (coords hdim) v)(σ:Equiv.Perm (Ix n)):
    cycleBound n≤normPerimeter (v ∘ σ):=by
  rw [←norm_perimeter_coords (coords hdim)]
  exact hamiltonian hn ((maximal_norm_iff _ _).mp hv) σ

theorem arbitrary_normed_total {n:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    [FiniteDimensional ℝ E](hdim:Module.finrank ℝ E=n)(hn:2≤n)(v:Ix n→E)
    (hv:MaximalInNorm (coords hdim) v):
    ((n:ℝ)/2)*cycleBound n≤normTotalEdges v ∧ ((n:ℝ)+1)^2/2<normTotalEdges v:=by
  rw [←norm_total_coords (coords hdim)]
  have h:= (maximal_norm_iff _ _).mp hv
  exact ⟨total_edges_lower hn h (normGauge_symm _),total_edges_strict_improvement hn h (normGauge_symm _)⟩

abbrev EuclidPlane := EuclideanSpace ℝ (Fin 2)
def euclidCoords : EuclidPlane ≃ₗ[ℝ] Vec 2:=(EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv

lemma euclid_norm_eq (x:Vec 2): ‖euclidCoords.symm x‖=euclidLength x:=by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_succ,Fin.sum_univ_one]
  simp [euclidLength,Real.norm_eq_abs,sq_abs,euclidCoords]

/-- Sharpness in actual Mathlib Euclidean normed plane, not merely an
abstract positively homogeneous function. -/
theorem actual_euclid_sharp:
    ∃ v:Ix 2→EuclidPlane,MaximalInNorm euclidCoords v ∧ normPerimeter v=3*Real.sqrt 3:=by
  let v:=euclidCoords.symm ∘ regular
  have E:euclidCoords ∘ v=regular:=by funext i; simp [v]
  have gauge_ext (G H:Gauge 2)(he:G.length=H.length):G=H:=by
    cases G; cases H; cases he; rfl
  have hG:normGauge euclidCoords=euclidGauge:=by
    apply gauge_ext
    funext x
    exact euclid_norm_eq x
  refine ⟨v,?_ ,?_⟩
  · apply (maximal_norm_iff _ _).mpr
    rw [E,hG]
    exact regular_maximal
  · rw [←norm_perimeter_coords euclidCoords,E,hG]
    exact regular_perimeter

#print axioms arbitrary_normed_plane
#print axioms arbitrary_normed_hamiltonian
#print axioms arbitrary_normed_total
#print axioms actual_euclid_sharp
end Lassak

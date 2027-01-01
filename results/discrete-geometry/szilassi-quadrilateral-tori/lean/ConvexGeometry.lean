import Geometry
import Mathlib.Analysis.Convex.Combination

open Finset Set Function Topology
open scoped BigOperators
noncomputable section
namespace Szilassi

variable {n:ℕ} (P:Fin n→Row)

-- Positive denominator and a complete set of isolating functionals
-- certify affine independence, not merely pairwise distinct points.
theorem affineIndependent_of_isolators {S:Finset (Fin n)}
    (hP:∀ u,0<P u 3)
    (hi:∀ v∈S,∃ c:Row,Isolates P S v c) :
    AffineIndependent ℝ (fun v:S=>point (P v)) := by
  rw [affineIndependent_iff]
  intro t w hsum he v hv
  obtain ⟨c,hc⟩ := hi v v.property
  have E0 (j:Fin 3) : ∑ u∈t,w u*point (P u) j=0 := by
    have H := congrFun he j
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using H
  have ze : ∑ u∈t,w u*affine c (point (P u))=0 := by
    unfold affine
    simp_rw [mul_add,mul_left_comm (w _) ((c _ : ℝ))]
    simp_rw [Finset.sum_add_distrib,←Finset.mul_sum]
    rw [←Finset.sum_mul,hsum,E0 0,E0 1,E0 2]
    ring
  have one : ∑ u∈t,w u*affine c (point (P u))=w v*affine c (point (P v)) := by
    apply Finset.sum_eq_single v
    · intro u hu huv
      have H : (u:Fin n)≠(v:Fin n) := fun He=>huv (Subtype.ext He)
      rw [affine_point_zero (hP u) (hc.2 u u.property H),mul_zero]
    · exact fun H=>False.elim (H hv)
  rw [one] at ze
  exact (mul_eq_zero.mp ze).resolve_right (affine_point_pos (hP v) hc.1).ne'

def vertexWeight (v:Fin n) (u:Fin n) : ℝ := if u=v then 1 else 0

theorem vertexWeight_simplex {S:Finset (Fin n)} {v:Fin n} (hv:v∈S) :
    InSimplex S (vertexWeight v) := by
  refine ⟨?_,?_,?_⟩
  · intro u
    by_cases h:u=v <;> simp [vertexWeight,h]
  · simp [vertexWeight]
  · intro u hu
    have hn:u≠v := fun h=>hu (h ▸ hv)
    simp [vertexWeight,hn]

theorem bary_vertex (v:Fin n) : bary P (vertexWeight v)=point (P v) := by
  funext j
  simp [bary,vertexWeight]

theorem vertex_mem_simplexImage {S:Finset (Fin n)} {v:Fin n} (hv:v∈S) :
    point (P v)∈simplexImage P S :=
  ⟨vertexWeight v,vertexWeight_simplex hv,bary_vertex P v⟩

theorem simplexImage_mono {A B:Finset (Fin n)} (h:A⊆B) :
    simplexImage P A⊆simplexImage P B := by
  rintro z ⟨w,hw,rfl⟩
  exact ⟨w,simplex_mono h hw,rfl⟩

theorem convex_simplexImage (S:Finset (Fin n)) :
    Convex ℝ (simplexImage P S) := by
  rintro u ⟨x,hx,rfl⟩ v ⟨y,hy,rfl⟩ a b ha hb hab
  refine ⟨fun i=>a*x i+b*y i,⟨?_,?_,?_⟩,?_⟩
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp_rw [Finset.sum_add_distrib,←Finset.mul_sum,hx.2.1,hy.2.1,mul_one]
    exact hab
  · intro i hi
    simp [hx.2.2 i hi,hy.2.2 i hi]
  · funext j
    simp only [bary,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]
    simp_rw [Finset.sum_add_distrib,←Finset.mul_sum]

theorem simplexImage_eq_convexHull (S:Finset (Fin n)) :
    simplexImage P S=convexHull ℝ ((fun i=>point (P i)) '' (S:Set (Fin n))) := by
  apply Set.Subset.antisymm
  · rintro z ⟨w,hw,rfl⟩
    have hsum : ∑ v∈S,w v=1 := by
      rw [Finset.sum_subset (Finset.subset_univ S) (fun v _ hv=>hw.2.2 v hv)]
      exact hw.2.1
    have H : ∑ v∈S,w v • point (P v) ∈ convexHull ℝ ((fun i=>point (P i)) '' (S:Set (Fin n))) :=
      (convex_convexHull ℝ _).sum_mem (fun v hv=>hw.1 v) hsum
        (fun v hv=>subset_convexHull ℝ _ ⟨v,hv,rfl⟩)
    have E : ∑ v∈S,w v • point (P v)=bary P w := by
      rw [Finset.sum_subset (Finset.subset_univ S) (fun v _ hv=>by rw [hw.2.2 v hv,zero_smul])]
      funext j
      simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,bary]
    rwa [E] at H
  · apply convexHull_min _ (convex_simplexImage P S)
    rintro z ⟨v,hv,rfl⟩
    exact vertex_mem_simplexImage P hv

theorem point_injective_from_embedding {m:ℕ} (T:Fin m→Tri n)
    (hused:∀ v:Fin n,∃ i:Fin m,v∈vertices (T i))
    (hI:Function.Injective (baryMap P T)) :
    Function.Injective (fun v=>point (P v)) := by
  intro v u h
  obtain ⟨i,hi⟩ := hused v
  obtain ⟨j,hj⟩ := hused u
  let x:Realization T := ⟨vertexWeight v,⟨i,vertexWeight_simplex hi⟩⟩
  let y:Realization T := ⟨vertexWeight u,⟨j,vertexWeight_simplex hj⟩⟩
  have H : x=y := hI (by change bary P (vertexWeight v)=bary P (vertexWeight u); rw [bary_vertex,bary_vertex]; exact h)
  have E := congrArg (fun q:Realization T=>q.1 v) H
  by_contra hn
  change vertexWeight v v=vertexWeight u v at E
  simp [vertexWeight,hn] at E

theorem range_baryMap {m:ℕ} (T:Fin m→Tri n) :
    Set.range (baryMap P T)=⋃ i:Fin m,simplexImage P (vertices (T i)) := by
  ext z
  constructor
  · rintro ⟨⟨w,hw⟩,rfl⟩
    obtain ⟨i,hi⟩:=hw
    exact Set.mem_iUnion.mpr ⟨i,w,hi,rfl⟩
  · intro hz
    obtain ⟨i,w,hw,rfl⟩ := Set.mem_iUnion.mp hz
    exact ⟨⟨w,⟨i,hw⟩⟩,rfl⟩

end Szilassi

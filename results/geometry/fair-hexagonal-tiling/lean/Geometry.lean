import Assemble
import Stable
import Transfer
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open Set MeasureTheory
open scoped NNReal ENNReal
namespace Honey
noncomputable section
def tile (q : Polygon) : Set Raw := convexHull ℝ (range q)
def refTile (c : Cell) := tile (ref c)
def StrictHex (q : Polygon) : Prop :=
  Function.Injective q ∧ ∀ i j : Fin 6, j≠i → j≠i+1 → 0<det (q (i+1)-q i) (q j-q i)
def OnEdge (p : Assignment) (c : Cell) (i : Fin 6) : Set Raw :=
  segment ℝ (polygon p c i) (polygon p c (i+1))
def sameSide (c d : Cell) (i j : Fin 6) : Prop :=
  vertex c i=vertex d (j+1) ∧ vertex c (i+1)=vertex d j
def CommonEdge (p : Assignment) (c d : Cell) : Prop :=
  ∃ i j : Fin 6, sameSide c d i j ∧ tile (polygon p c) ∩ tile (polygon p d) = OnEdge p c i
def CommonVertex (p : Assignment) (c d : Cell) : Prop :=
  ∃ i j : Fin 6, vertex c i=vertex d j ∧
    tile (polygon p c) ∩ tile (polygon p d) = {polygon p c i}
def Congruent (A B : Set Raw) : Prop :=
  ∃ f : Raw ≃ Raw, (∀ x y, len (f x-f y)=len (x-y)) ∧ f '' A=B
theorem polygon_ref (c : Cell) : polygon cast c=ref c := rfl
theorem tile_compact (q : Polygon) : IsCompact (tile q) :=
  (finite_range q).isCompact_convexHull ℝ
theorem tile_convex (q : Polygon) : Convex ℝ (tile q) := convex_convexHull _ _
def ReferenceInput : Prop :=
  (∀ x : Raw, ∃ c, x∈refTile c) ∧
  (∀ c d, c≠d → refTile c ∩ refTile d=∅ ∨ CommonEdge cast c d ∨ CommonVertex cast c d) ∧
  (∀ c d, c≠d → Disjoint (interior (refTile c)) (interior (refTile d)))

-- Existing geometric stability of a periodic polygon fan (He §5).
-- Exact coordinates above, permanent shared vertex labels, constant chosen
-- for the whole reference mesh, no fair/equal-metric/incongruence assertion.
def FanInput : Prop :=
  ∃ δ : ℝ, 0<δ ∧ ∀ p : Assignment,
    (∀ v : Cell, len (physical (p v)-physical (cast v)) < δ) →
    ∃ (g : Raw → Raw) (K : ℝ≥0),
      K<1 ∧ LipschitzWith K g ∧
      (∀ c i, ref c i+g (ref c i)=polygon p c i) ∧
      (∀ c, (fun x => x+g x) '' refTile c=tile (polygon p c)) ∧
      (∀ c i, (fun x => x+g x) '' OnEdge cast c i=OnEdge p c i) ∧
      (∀ c, StrictHex (polygon p c) ∧ (interior (tile (polygon p c))).Nonempty)

-- Classical shoelace and cyclic/reversed boundary order of a Euclidean
-- congruence of two strictly convex labelled polygons (He §2).
def ShoelaceInput : Prop := ∀ q : Polygon, StrictHex q →
    volume (tile q)=ENNReal.ofReal |area q|
def CycleInput : Prop := ∀ q r : Polygon, StrictHex q → StrictHex r →
    Congruent (tile q) (tile r) → ∃ σ : Fin 6 ≃ Fin 6, dihedral σ ∧
      ∀ k, len (side q k)=len (side r (σ k))

structure GeometricTiling (p : Assignment) : Prop where
  shape : ∀ c, StrictHex (polygon p c) ∧ (interior (tile (polygon p c))).Nonempty
  cover : ∀ x : Raw, ∃ c, x∈tile (polygon p c)
  incidences : ∀ c d, c≠d →
    tile (polygon p c) ∩ tile (polygon p d) = ∅ ∨ CommonEdge p c d ∨ CommonVertex p c d
  noOverlap : ∀ c d, c≠d → Disjoint (interior (tile (polygon p c))) (interior (tile (polygon p d)))
  meshHomeomorphism : ∃ h : Raw ≃ₜ Raw,
    (∀ c i, h (ref c i)=polygon p c i) ∧
    (∀ c, h '' refTile c=tile (polygon p c)) ∧
    (∀ c i, h '' OnEdge cast c i=OnEdge p c i)
theorem realize {p : Assignment}
    (R : ReferenceInput) (g : Raw → Raw) (K : ℝ≥0) (hK : K<1) (hg : LipschitzWith K g)
    (vert : ∀ c i, ref c i+g (ref c i)=polygon p c i)
    (im : ∀ c, (fun x => x+g x) '' refTile c=tile (polygon p c))
    (ed : ∀ c i, (fun x => x+g x) '' OnEdge cast c i=OnEdge p c i)
    (strict : ∀ c, StrictHex (polygon p c) ∧ (interior (tile (polygon p c))).Nonempty) :
    GeometricTiling p := by
  obtain ⟨h,hh,hi⟩ := Fair.stable g hg hK
  have I (c : Cell) : h '' refTile c=tile (polygon p c) := by
    simpa only [hh] using im c
  have EI (c : Cell) (i : Fin 6) : h '' OnEdge cast c i=OnEdge p c i := by
    simpa only [hh] using ed c i
  have V (c : Cell) (i : Fin 6) : h (ref c i)=polygon p c i := by rw [hh,vert]
  refine ⟨strict,?_,?_,?_,⟨h,V,I,EI⟩⟩
  · intro y
    obtain ⟨c,hc⟩ := R.1 (h.symm y)
    exact ⟨c,by rw [← I]; exact ⟨_,hc,h.apply_symm_apply y⟩⟩
  · intro c d hcd
    have H : tile (polygon p c) ∩ tile (polygon p d)=h '' (refTile c ∩ refTile d) := by rw [hi,I,I]
    rcases R.2.1 c d hcd with dis|⟨i,j,hij,E⟩|⟨i,j,hij,E⟩
    · exact Or.inl (by rw [H,dis,image_empty])
    · right; left
      change refTile c ∩ refTile d = OnEdge cast c i at E
      exact ⟨i,j,hij,by rw [H,E,EI]⟩
    · right; right
      change refTile c ∩ refTile d = {ref c i} at E
      exact ⟨i,j,hij,by rw [H,E,image_singleton,V]⟩
  · intro c d hcd
    rw [← I,← I,← h.image_interior,← h.image_interior]
    exact (R.2.2 c d hcd).image (h.injective.injOn : Set.InjOn h Set.univ) (subset_univ _) (subset_univ _)
end
end Honey

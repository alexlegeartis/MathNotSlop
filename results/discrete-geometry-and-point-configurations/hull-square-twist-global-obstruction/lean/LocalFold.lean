import LocalData

namespace SquareTwist

/-- The angular circle model for a single-vertex fold, in units of π/4.
Each sector is mapped isometrically by an angular translation or reflection;
the signed slopes alternate. Layer orders only matter where sectors overlap.
A taco-tortilla intersection of a folded ray and a third sector is tested
exactly at its interior. Distinct folded ray positions exclude taco-taco
coincidence. The ranks used here are local to this one vertex. -/
structure AngularState (gap : Fin 4 → Fin 8) (mv : Fin 4 → MV) where
  pos : Fin 4 → ℤ
  rank : Fin 4 → ℕ
  lengths : ∀ i, |pos (i+1)-pos i| = (gap i).val
  turn : ∀ i, (pos (i+1)>pos i) ↔ ¬ (pos i>pos (i+3))
  distinct_rays : Function.Injective pos
  distinct_ranks : Function.Injective rank
  mv_constraint : ∀ i, (rank i>rank (i+3)) ↔ ((mv i=MV.M) ↔ (pos (i+1)>pos i))
  taco : ∀ i k, k≠i → k≠i+3 → min (pos k) (pos (k+1))<pos i → pos i<max (pos k) (pos (k+1)) →
       (rank i>rank k ↔ rank (i+3)>rank k)

/-- The template has folded ray angles 0,1,−1,2 and local top-to-bottom sector
order 2,3,0,1. The unique small angle is the indicated M/V crimp. -/
def templatePos : Fin 4 → ℤ := ![0,1,-1,2]
def templateRank : Fin 4 → ℕ := ![1,0,3,2]

def localTemplate : AngularState templateGap rayMV where
  pos := templatePos
  rank := templateRank
  lengths := by decide
  turn := by decide
  distinct_rays := by intro i j; fin_cases i <;> fin_cases j <;> decide
  distinct_ranks := by intro i j; fin_cases i <;> fin_cases j <;> decide
  mv_constraint := by decide
  taco := by decide

/-- Every actual labeled interior vertex admits a checked noncrossing angular
fold certificate, in its own cyclic orientation (or its reflected orientation). -/
def localAngularFold (p i : Fin 4) : AngularState (angleGap p i) (fun r => (crease (rayEdge p i r)).full.mv) := by
  have hg : angleGap p i=templateGap := funext (exact_sector_gaps p i)
  have hm : (fun r => (crease (rayEdge p i r)).full.mv)=rayMV := funext (fun r=>(exact_rays p i r).2.2.1)
  rw [hg,hm]
  exact localTemplate

/-- Every interior endpoint is one of the checked local configurations. -/
theorem every_interior_vertex_local (v : ZP) (hv : v∈endpoints) (hi : InteriorZ v) :
    ∃ p i : Fin 4, v=diamondVertex p i ∧ Nonempty (AngularState (angleGap p i) (fun r => (crease (rayEdge p i r)).full.mv)) := by
  have hd : v∈diamonds := by rw [←exact_interior_vertices]; exact Finset.mem_filter.mpr ⟨hv,hi⟩
  unfold diamonds at hd
  obtain ⟨L,hL,hvL⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hd)
  obtain ⟨p,rfl⟩ := List.mem_ofFn.mp hL
  obtain ⟨i,hei⟩ := List.mem_ofFn.mp hvL
  exact ⟨p,i,hei.symm,⟨localAngularFold p i⟩⟩

end SquareTwist

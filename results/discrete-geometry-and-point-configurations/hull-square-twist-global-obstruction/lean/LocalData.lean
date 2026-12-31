import Edges

namespace SquareTwist
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def InteriorZ (p : ZP) : Prop := 0<p.1 ∧ p.1<20 ∧ 0<p.2 ∧ p.2<20
instance instInteriorZDec (p : ZP) : Decidable (InteriorZ p) := inferInstanceAs (Decidable (0<p.1 ∧ p.1<20 ∧ 0<p.2 ∧ p.2<20))
def SheetZ (p : ZP) : Prop := 0≤p.1 ∧ p.1≤20 ∧ 0≤p.2 ∧ p.2≤20
instance instSheetZDec (p : ZP) : Decidable (SheetZ p) := inferInstanceAs (Decidable (0≤p.1 ∧ p.1≤20 ∧ 0≤p.2 ∧ p.2≤20))

def endpoints : Finset ZP := ((List.ofFn fun e : Fin 40 => [(crease e).full.edge.a,(crease e).full.edge.b]).flatten).toFinset
def diamonds : Finset ZP := ((List.ofFn fun p : Fin 4 => List.ofFn (diamondVertex p)).flatten).toFinset

theorem exact_interior_vertices : endpoints.filter InteriorZ = diamonds := by decide
lemma diamond_card : diamonds.card=16 := by decide
lemma endpoint_in_sheet (v : ZP) (hv : v∈endpoints) : SheetZ v := by
  have h : ∀ a ∈ endpoints, SheetZ a := by decide
  exact h v hv

def incident (v : ZP) (e : Fin 40) : Prop := (crease e).full.edge.a=v ∨ (crease e).full.edge.b=v
instance instIncidentDec (v : ZP) (e : Fin 40) : Decidable (incident v e) :=
  inferInstanceAs (Decidable ((crease e).full.edge.a=v ∨ (crease e).full.edge.b=v))
def other (v : ZP) (e : Fin 40) : ZP := if (crease e).full.edge.a=v then (crease e).full.edge.b else (crease e).full.edge.a

def octant : Fin 8 → ZP := ![(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1)]
def rayBase : Fin 4 → Fin 8 := ![2,3,5,0]
def rayMV : Fin 4 → MV := ![MV.V,MV.M,MV.M,MV.M]
def rayAngle (p i r : Fin 4) : Fin 8 := (⟨2*i.val,by omega⟩ : Fin 8) + (if ccw p then rayBase r else -rayBase r)
def rayDir (p i r : Fin 4) : ZP := octant (rayAngle p i r)

def rayEdge : Fin 4 → Fin 4 → Fin 4 → Fin 40 := ![![![19,14,11,20],![1,6,14,13],![4,5,6,0],![12,11,5,10]],![![36,28,30,37],![31,30,24,29],![22,24,23,20],![12,23,28,27]],![![19,15,17,21],![18,17,9,16],![7,9,8,3],![2,8,15,13]],![![38,35,32,39],![18,26,35,34],![22,25,26,21],![33,32,25,29]]]
def rayLength : Fin 4 → Fin 4 → Fin 4 → ℤ := ![![![10,4,4,2],![5,4,4,2],![5,4,4,1],![10,4,4,1]],![![5,4,4,1],![5,4,4,2],![10,4,4,2],![10,4,4,1]],![![10,4,4,2],![10,4,4,1],![5,4,4,1],![5,4,4,2]],![![5,4,4,1],![10,4,4,1],![10,4,4,2],![5,4,4,2]]]

/- Each interior vertex has exactly the four designated rays, no hidden crossing
or missing local incidence. The subsequent planar graph certificate excludes
interior intersections not at an endpoint. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem ray_incident_exact (p i : Fin 4) : ∀ e : Fin 40,
    incident (diamondVertex p i) e ↔ ∃ r : Fin 4, e=rayEdge p i r := by
  fin_cases p <;> fin_cases i <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem exact_rays (p i : Fin 4) : ∀ r : Fin 4,
    0<rayLength p i r ∧
    incident (diamondVertex p i) (rayEdge p i r) ∧
    (crease (rayEdge p i r)).full.mv=rayMV r ∧
    other (diamondVertex p i) (rayEdge p i r)=addZ (diamondVertex p i) (smulZ (rayLength p i r) (rayDir p i r)) := by
  fin_cases p <;> fin_cases i <;> decide

def angleGap (p i r : Fin 4) : Fin 8 :=
  if ccw p then rayAngle p i (r+1)-rayAngle p i r else rayAngle p i r-rayAngle p i (r+1)
def templateGap : Fin 4 → Fin 8 := ![1,2,3,2]

theorem exact_sector_gaps (p i : Fin 4) : ∀ r : Fin 4, angleGap p i r=templateGap r := by
  fin_cases p <;> fin_cases i <;> decide

lemma ray_distinct (p i : Fin 4) : Function.Injective (rayEdge p i) := by
  have hh : ∀ a b : Fin 4, rayEdge p i a=rayEdge p i b → a=b := by
    fin_cases p <;> fin_cases i <;> decide
  exact hh

def angularSum : Fin 4 → ℕ := fun r => (templateGap r).val
lemma crimp_smallest : angularSum 0<angularSum 1 ∧ angularSum 0<angularSum 3 ∧
    rayMV 0≠rayMV 1 := by decide
lemma crimp_residual : angularSum 3+angularSum 1-angularSum 0=angularSum 2 ∧
    rayMV 2=rayMV 3 := by decide
lemma kawasaki_maekawa : angularSum 0+angularSum 2=4 ∧ angularSum 1+angularSum 3=4 ∧
    rayMV 0=MV.V ∧ rayMV 1=MV.M ∧ rayMV 2=MV.M ∧ rayMV 3=MV.M := by decide

end SquareTwist

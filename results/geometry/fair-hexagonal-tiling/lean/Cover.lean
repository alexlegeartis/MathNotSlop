import Core
import Mathlib.Algebra.Order.Floor.Ring
namespace Honey
def hex (x y : ℝ) : Prop :=
  -1 ≤ y ∧ y ≤ 1 ∧ -2 ≤ x+y ∧ x+y ≤ 2 ∧ -2 ≤ x-y ∧ x-y ≤ 2
def rawTile (c : Cell) : Set Raw :=
  {p | hex (p.1-(center c).1) (p.2-(center c).2)}
set_option maxHeartbeats 1200000 in
theorem raw_cover (p : Raw) : ∃ c, p ∈ rawTile c := by
  obtain ⟨x,y⟩ := p
  let i := ⌊x/3+1/2⌋
  let j := ⌊(y-i)/2+1/2⌋
  have a : (i:ℝ) ≤ x/3+1/2 := Int.floor_le _
  have b : x/3+1/2 < (i:ℝ)+1 := Int.lt_floor_add_one _
  have c : (j:ℝ) ≤ (y-i)/2+1/2 := Int.floor_le _
  have d : (y-i)/2+1/2 < (j:ℝ)+1 := Int.lt_floor_add_one _
  by_cases e : x-3*i+(y-(i+2*j)) > 2
  · refine ⟨(i+1,j),?_⟩
    simp only [rawTile,Set.mem_setOf_eq,hex,center]
    push_cast
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  by_cases f : x-3*i+(y-(i+2*j)) < -2
  · refine ⟨(i-1,j),?_⟩
    simp only [rawTile,Set.mem_setOf_eq,hex,center]
    push_cast
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  by_cases g : x-3*i-(y-(i+2*j)) > 2
  · refine ⟨(i+1,j-1),?_⟩
    simp only [rawTile,Set.mem_setOf_eq,hex,center]
    push_cast
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  by_cases k : x-3*i-(y-(i+2*j)) < -2
  · refine ⟨(i-1,j+1),?_⟩
    simp only [rawTile,Set.mem_setOf_eq,hex,center]
    push_cast
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  refine ⟨(i,j),?_⟩
  simp only [rawTile,Set.mem_setOf_eq,hex,center]
  push_cast
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
theorem raw_neighbor {p : Raw} {c d : Cell} (hp : p ∈ rawTile c) (hq : p ∈ rawTile d)
    (ne : c ≠ d) :
    d-c ∈ ({(0,1),(0,-1),(1,0),(1,-1),(-1,0),(-1,1)} : Finset Cell) := by
  simp only [rawTile,Set.mem_setOf_eq,hex] at hp hq
  obtain ⟨a,b,e,f,g,h⟩ := hp
  obtain ⟨i,j,k,l,m,n⟩ := hq
  have X : |(center d).1 - (center c).1| ≤ 4 := by
    rw [abs_le]
    constructor
    · exact_mod_cast (show (-4:ℝ) ≤ ((center d).1:ℝ) - (center c).1 by linarith)
    · exact_mod_cast (show ((center d).1:ℝ) - (center c).1 ≤ 4 by linarith)
  have Y : |(center d).2 - (center c).2| ≤ 2 := by
    rw [abs_le]
    constructor
    · exact_mod_cast (show (-2:ℝ) ≤ ((center d).2:ℝ) - (center c).2 by linarith)
    · exact_mod_cast (show ((center d).2:ℝ) - (center c).2 ≤ 2 by linarith)
  rw [abs_le] at X Y
  change -4 ≤ 3*d.1-3*c.1 ∧ 3*d.1-3*c.1 ≤ 4 at X
  change -2 ≤ d.1+2*d.2-(c.1+2*c.2) ∧ d.1+2*d.2-(c.1+2*c.2) ≤ 2 at Y
  have N : ¬(c.1=d.1 ∧ c.2=d.2) := fun h => ne (Prod.ext h.1 h.2)
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub]
  omega
end Honey

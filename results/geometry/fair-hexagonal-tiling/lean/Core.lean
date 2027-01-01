import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
open scoped BigOperators
namespace Honey
abbrev Cell := ℤ × ℤ
abbrev Raw := ℝ × ℝ
abbrev Polygon := Fin 6 → Raw
noncomputable section

def s : ℝ := Real.sqrt 3 / 2
theorem s_pos : 0 < s := by unfold s; positivity
theorem s_sq : s^2 = 3/4 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  unfold s; nlinarith
def dot (a b : Raw) : ℝ := a.1*b.1+a.2*b.2
def det (a b : Raw) : ℝ := a.1*b.2-a.2*b.1
def lensq (a : Raw) : ℝ := dot a a
def len (a : Raw) : ℝ := Real.sqrt (lensq a)
def physical (a : Raw) : Raw := (a.1/2,s*a.2)
def cast (v : Cell) : Raw := (v.1,v.2)
def center (c : Cell) : Cell := (3*c.1,c.1+2*c.2)
def offset : Fin 6 → Cell := ![(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)]
def vertex (c : Cell) (i : Fin 6) : Cell := center c + offset i
def ref (c : Cell) (i : Fin 6) : Raw := physical (cast (vertex c i))
def baseD (v : Cell) : Raw := if v.1 % 3 = 2 then (1/10,1/5) else 0
def base (t : ℝ) (v : Cell) : Raw := cast v + t • baseD v
def basePoly (t : ℝ) (c : Cell) : Polygon := fun i => physical (base t (vertex c i))
def side (q : Polygon) (i : Fin 6) := q (i+1)-q i
def area (q : Polygon) : ℝ := (∑ i, det (q i) (q (i+1)))/2
def perimeter (q : Polygon) : ℝ := ∑ i, len (side q i)

theorem center_add (a b : Cell) : center (a+b)=center a+center b := by
  apply Prod.ext <;> simp [center] <;> ring
theorem center_zero : center 0=0 := by apply Prod.ext <;> simp [center]
theorem center_sub (a b : Cell) : center (a-b)=center a-center b := by
  apply Prod.ext <;> simp [center] <;> ring
theorem center_inj : Function.Injective center := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp [center] at h₁ h₂
  exact Prod.ext (by omega) (by omega)
theorem vertex_add (a b : Cell) (i : Fin 6) :
    vertex (a+b) i=center a+vertex b i := by
  simp [vertex,center_add,add_assoc]
theorem cast_add (a b : Cell) : cast (a+b)=cast a+cast b := by
  apply Prod.ext <;> push_cast <;> simp [cast]
theorem physical_add (a b : Raw) : physical (a+b)=physical a+physical b := by
  apply Prod.ext <;> simp [physical] <;> ring
theorem physical_sub (a b : Raw) : physical (a-b)=physical a-physical b := by
  apply Prod.ext <;> simp [physical] <;> ring
theorem baseD_center (c v : Cell) : baseD (center c+v)=baseD v := by
  simp [baseD,center,Int.add_emod]
theorem base_translate (t : ℝ) (c v : Cell) :
    base t (center c+v)=cast (center c)+base t v := by
  simp [base,cast_add,baseD_center,add_assoc]
theorem basePoly_translate (t : ℝ) (a b : Cell) (i : Fin 6) :
    basePoly t (a+b) i=physical (cast (center a))+basePoly t b i := by
  simp [basePoly,vertex_add,base_translate,physical_add]
theorem area_translate (q : Polygon) (d : Raw) :
    area (fun i => d + q i) = area q := by
  unfold area
  simp [Fin.sum_univ_succ,det] <;> ring
theorem perimeter_translate (q : Polygon) (d : Raw) :
    perimeter (fun i => d+q i)=perimeter q := by
  unfold perimeter
  apply Finset.sum_congr rfl
  intro i hi
  simp [side]
theorem basePoly_zero (t : ℝ) (i : Fin 6) :
    basePoly t 0 i =
    ![(1+t/20,s*(t/5)),(1/2,s),(-1/2+t/20,s*(1+t/5)),
      (-1,0),(-1/2+t/20,s*(-1+t/5)),(1/2,-s)] i := by
  fin_cases i <;> apply Prod.ext <;>
   norm_num [basePoly,physical,base,baseD,cast,vertex,center,offset] <;> ring <;> simp
theorem base_area (t : ℝ) (c : Cell) : area (basePoly t c)=3*s := by
  rw [show basePoly t c = fun i => physical (cast (center c))+basePoly t 0 i by
       funext i; simpa using basePoly_translate t c 0 i]
  rw [area_translate]
  unfold area
  simp [Fin.sum_univ_succ,det,basePoly_zero] <;> ring
theorem base_perimeter (t : ℝ) (c : Cell) : perimeter (basePoly t c)=perimeter (basePoly t 0) := by
  rw [show basePoly t c = fun i => physical (cast (center c))+basePoly t 0 i by
       funext i; simpa using basePoly_translate t c 0 i]
  exact perimeter_translate _ _
end
end Honey

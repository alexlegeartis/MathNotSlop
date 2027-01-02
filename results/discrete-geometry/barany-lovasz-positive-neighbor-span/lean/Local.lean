import Base
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Finset.Image
noncomputable section
namespace BL
/-- Affine chart of a square side: first coordinate is transverse along the edge,
 second is height, third is the outward displacement divided by t. -/
abbrev P3 := ℝ × ℝ × ℝ
inductive LocalV where | v : Fin 4 → LocalV | a : Fin 4 → LocalV | b : Fin 4 → LocalV
  deriving DecidableEq, Fintype
def corner (i : Fin 4) : P3 := ![(-1,1,0),(1,1,0),(1,-1,0),(-1,-1,0)] i
def aring (i : Fin 4) : P3 := ![(0,1/2,1),(1/2,0,1),(0,-1/2,1),(-1/2,0,1)] i
def bring (i : Fin 4) : P3 := ![(0,1/4,11/10),(1/4,0,11/10),(0,-1/4,11/10),(-1/4,0,11/10)] i
def loca : LocalV → P3 | .v i => corner i | .a i => aring i | .b i => bring i
inductive LocalF where | va : Fin 4 → LocalF | av : Fin 4 → LocalF | ab : Fin 4 → LocalF | top : LocalF
  deriving DecidableEq, Fintype
def vs (i : Fin 4) : ℝ × ℝ := ![(0,1),(1,0),(0,-1),(-1,0)] i
def diag (i : Fin 4) : ℝ × ℝ := ![(1,1),(1,-1),(-1,-1),(-1,1)] i
def eval (f : LocalF) (p : P3) : ℝ := match f with
  | .va i => (vs i).1*p.1+(vs i).2*p.2.1+(1/2)*p.2.2-1
  | .av i => (diag i).1*p.1+(diag i).2*p.2.1+(3/2)*p.2.2-2
  | .ab i => (diag i).1*p.1+(diag i).2*p.2.1+(5/2)*(p.2.2-1)-1/2
  | .top => p.2.2-11/10
def localFace : LocalF → Finset LocalV
  | .va i => {.v i,.v (i+1),.a i}
  | .av i => {.a i,.a (i+1),.v (i+1)}
  | .ab i => {.a i,.a (i+1),.b (i+1),.b i}
  | .top => {.b 0,.b 1,.b 2,.b 3}
lemma local_support (f : LocalF) (w : LocalV) : eval f (loca w) ≤ 0 ∧
    (eval f (loca w)=0 ↔ w∈localFace f) := by
  cases f <;> cases w
  all_goals first | (rename_i i j; fin_cases i <;> fin_cases j) | (rename_i i; fin_cases i)
  all_goals norm_num [eval,loca,corner,aring,bring,vs,diag,localFace,Fin.add_def,Fin.sub_def,Matrix.cons_val_two,Matrix.cons_val_three] <;> decide
end BL

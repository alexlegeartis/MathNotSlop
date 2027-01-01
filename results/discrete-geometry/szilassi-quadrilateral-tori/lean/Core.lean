import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

open Finset Set Function Topology
open scoped BigOperators
namespace Szilassi
noncomputable section

abbrev Row := Fin 4 → ℤ
abbrev Point := Fin 3 → ℝ
abbrev Tri (n:ℕ) := Fin n × Fin n × Fin n

def vertices {n:ℕ} (t:Tri n) : Finset (Fin n) := {t.1,t.2.1,t.2.2}
def dot (c p:Row) : ℤ := c 0*p 0+c 1*p 1+c 2*p 2+c 3*p 3

def point (p:Row) : Point :=
  ![(p 0:ℝ)/(p 3:ℝ), (p 1:ℝ)/(p 3:ℝ), (p 2:ℝ)/(p 3:ℝ)]
def affine (c:Row) (x:Point) : ℝ :=
  (c 0:ℝ)*x 0+(c 1:ℝ)*x 1+(c 2:ℝ)*x 2+(c 3:ℝ)

theorem affine_point (c p:Row) (hp:0<p 3) : affine c (point p)=(dot c p:ℝ)/(p 3:ℝ) := by
  have H : (p 3:ℝ)≠0 := by exact_mod_cast hp.ne'
  simp [affine,point,dot]
  field_simp

theorem affine_point_pos {c p:Row} (hp:0<p 3) (hd:0<dot c p) : 0<affine c (point p) := by
  rw [affine_point c p hp]
  exact div_pos (by exact_mod_cast hd) (by exact_mod_cast hp)
theorem affine_point_neg {c p:Row} (hp:0<p 3) (hd:dot c p<0) : affine c (point p)<0 := by
  rw [affine_point c p hp]
  exact div_neg_of_neg_of_pos (by exact_mod_cast hd) (by exact_mod_cast hp)
theorem affine_point_zero {c p:Row} (hp:0<p 3) (hd:dot c p=0) : affine c (point p)=0 := by
  rw [affine_point c p hp,hd]
  norm_num

def InSimplex {n:ℕ} (S:Finset (Fin n)) (w:Fin n→ℝ) : Prop :=
  (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧ ∀ i,i∉S→w i=0

abbrev Realization {n m:ℕ} (T:Fin m→Tri n) :=
  {w:Fin n→ℝ // ∃ i:Fin m,InSimplex (vertices (T i)) w}

def bary {n:ℕ} (P:Fin n→Row) (w:Fin n→ℝ) : Point :=
  fun j=>∑ i,w i*point (P i) j

theorem affine_bary {n:ℕ} (P:Fin n→Row) (c:Row) (w:Fin n→ℝ)
    (hw:∑ i,w i=1) :
    affine c (bary P w)=∑ i,w i*affine c (point (P i)) := by
  unfold affine bary
  simp_rw [mul_add,mul_comm (w _) ((c _ : ℝ)*_),mul_assoc]
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum]
  rw [← Finset.sum_mul,hw,one_mul]
  simp_rw [mul_comm (point (P _) _) (w _)]

theorem continuous_bary {n:ℕ} (P:Fin n→Row) : Continuous (bary P) := by
  unfold bary
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ (fun j hj=>(continuous_apply j).mul continuous_const)

def baryMap {n m:ℕ} (P:Fin n→Row) (T:Fin m→Tri n) : Realization T→Point :=
  fun w=>bary P w.1

theorem continuous_baryMap {n m:ℕ} (P:Fin n→Row) (T:Fin m→Tri n) :
    Continuous (baryMap P T) := (continuous_bary P).comp continuous_subtype_val

def simplexImage {n:ℕ} (P:Fin n→Row) (S:Finset (Fin n)) : Set Point :=
  {x|∃ w:Fin n→ℝ,InSimplex S w ∧ bary P w=x}

def FacePlane {n:ℕ} (P:Fin n→Row) (S:Finset (Fin n)) (c:Row) : Prop :=
  (c 0≠0∨c 1≠0∨c 2≠0)∧
  ∀ v:Fin n, if v∈S then dot c (P v)=0 else dot c (P v)≠0

def Isolates {n:ℕ} (P:Fin n→Row) (S:Finset (Fin n)) (v:Fin n) (c:Row) : Prop :=
  0<dot c (P v) ∧ ∀ u:Fin n,u∈S→u≠v→dot c (P u)=0

def Separates {n:ℕ} (P:Fin n→Row) (A B:Finset (Fin n)) (c:Row) : Prop :=
  ∀ v:Fin n, (v∈A→if v∈B then dot c (P v)=0 else 0<dot c (P v)) ∧
              (v∈B→if v∈A then dot c (P v)=0 else dot c (P v)<0)

end
end Szilassi

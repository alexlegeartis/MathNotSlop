import Scalar
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
noncomputable section
namespace MF
open MeasureTheory Set Filter Finset
open scoped Topology BigOperators

-- d+2 is the real Euclidean dimension; the product topology equals the
-- Euclidean topology in this finite-dimensional coordinate space.
abbrev V (d : ℕ) := Fin (d+2) → ℝ
def dot {d : ℕ} (u w : V d) : ℝ := ∑ j, u j * w j
def norm2 {d : ℕ} (u : V d) : ℝ := ∑ j, (u j)^2
abbrev sphere (d : ℕ) := {u : V d // norm2 u=1}
def f0 {d : ℕ} (u : V d) := u 0^2-u 1^2
def g0 {d : ℕ} (u : V d) := u 0^2+u 1^2
def f {d : ℕ} (u : sphere d) := f0 u.1
def g {d : ℕ} (u : sphere d) := g0 u.1
def basis {d : ℕ} (j : Fin (d+2)) : V d := fun k=> if k=j then 1 else 0
def A {d : ℕ} (u : V d) : V d := u 0 • basis 0-u 1 • basis 1

theorem dot_comm {d : ℕ} (u w : V d) : dot u w=dot w u := by unfold dot; simp_rw [mul_comm]
theorem dot_add {d : ℕ} (u v w : V d) : dot u (v+w)=dot u v+dot u w := by unfold dot; simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
theorem dot_sub {d : ℕ} (u v w : V d) : dot u (v-w)=dot u v-dot u w := by unfold dot; simp [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
theorem dot_smul {d : ℕ} (u v : V d) (r : ℝ) : dot u (r•v)=r*dot u v := by
  unfold dot; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; simp [Pi.smul_apply,smul_eq_mul]; ring
theorem dot_neg {d : ℕ} (u v : V d) : dot u (-v) = -dot u v := by unfold dot; simp [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
theorem dot_zero {d : ℕ} (u : V d) : dot u 0=0 := by simp [dot]
theorem dot_self {d : ℕ} (u : V d) : dot u u=norm2 u := by unfold dot norm2; simp [pow_two]
theorem norm2_nonneg {d : ℕ} (u : V d) : 0≤norm2 u := Finset.sum_nonneg fun _ _=>sq_nonneg _
theorem norm2_neg {d : ℕ} (u : V d) : norm2 (-u)=norm2 u := by simp [norm2,Pi.neg_apply]
theorem norm2_sub {d : ℕ} (u w : V d) :
    norm2 (u-w)=norm2 u+norm2 w-2*dot u w := by
  unfold norm2 dot
  rw [←Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro _ _; simp [Pi.sub_apply]; ring
theorem sq_coord_le {d : ℕ} (u : V d) (j : Fin (d+2)) : u j^2≤norm2 u :=
  Finset.single_le_sum (f:=fun i=>u i^2) (fun i _=>sq_nonneg _) (Finset.mem_univ _)
theorem f_bound {d : ℕ} (u : V d) : |f0 u|≤norm2 u := by
  unfold f0; apply abs_le.2
  constructor <;> linarith [sq_coord_le u 0,sq_coord_le u 1,sq_nonneg (u 0),sq_nonneg (u 1)]
theorem g_bound {d : ℕ} (u : V d) : 0≤g0 u ∧ g0 u≤norm2 u := by
  unfold g0; refine ⟨by positivity,?_⟩
  have he : (0:Fin (d+2))≠1 := by exact Fin.zero_ne_one
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (show ({0,1}:Finset (Fin (d+2)))⊆univ from Finset.subset_univ _) (fun j _ _=>sq_nonneg (u j))
  rwa [Finset.sum_pair he] at hh
theorem dot_basis {d : ℕ} (u : V d) (j : Fin (d+2)) : dot u (basis j)=u j := by
  unfold dot basis
  simp [mul_ite,Finset.sum_ite_eq']
theorem norm2_basis {d : ℕ} (j : Fin (d+2)) : norm2 (basis j)=1 := by
  rw [←dot_self,dot_basis]; simp [basis]
def U {d : ℕ} (j : Fin (d+2)) : sphere d := ⟨basis j,norm2_basis j⟩
def negU {d : ℕ} (u : sphere d) : sphere d := ⟨-u.1,by rw [norm2_neg,u.2]⟩
theorem f_even {d : ℕ} (u : V d) : f0 (-u)=f0 u := by simp [f0,Pi.neg_apply]
theorem f_basis_zero {d : ℕ} : f0 (basis (d:=d) 0)=1 := by simp [f0,basis,Ne.symm Fin.zero_ne_one]
theorem f_basis_one {d : ℕ} : f0 (basis (d:=d) 1)=-1 := by simp [f0,basis,Fin.zero_ne_one]
theorem f_nonconst {d : ℕ} : f (U (d:=d) 0)≠f (U (d:=d) 1) := by
  change f0 (basis (d:=d) 0)≠f0 (basis (d:=d) 1)
  rw [f_basis_zero,f_basis_one]; norm_num
theorem dot_A {d : ℕ} (u w : V d) : dot w (A u)=w 0*u 0-w 1*u 1 := by
  unfold A; rw [dot_sub,dot_smul,dot_smul,dot_basis,dot_basis]; ring
theorem dot_unit_le {d : ℕ} (u w : sphere d) : dot u.1 w.1≤1 := by
  have he:=norm2_sub u.1 w.1
  rw [u.2,w.2] at he
  linarith [norm2_nonneg (u.1-w.1)]

def supp {d : ℕ} (e : ℝ) (u : sphere d) := 1+e*f u
def K (d : ℕ) (e : ℝ) : Set (V d) := {x | ∀ u : sphere d, dot u.1 x≤supp e u}
def supportPoint {d : ℕ} (e : ℝ) (u : sphere d) : V d :=
  (1-e*f u)•u.1+(2*e)•A u.1

theorem supp_bounds {d : ℕ} (e : ℝ) (u : sphere d) :
    1-|e|≤supp e u ∧ supp e u≤1+|e| := by
  have hb : |f u|≤1 := by simpa [f,u.2] using f_bound u.1
  have hh : |e*f u|≤|e| := by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left hb (abs_nonneg e)
  unfold supp; exact ⟨by linarith [(abs_le.mp hh).1],by linarith [(abs_le.mp hh).2]⟩

theorem supportPoint_identity {d : ℕ} (e : ℝ) (u : sphere d) :
    dot u.1 (supportPoint e u)=supp e u := by
  unfold supportPoint supp
  rw [dot_add,dot_smul,dot_smul,dot_self,u.2,dot_A]
  unfold f f0
  ring

theorem support_gap {d : ℕ} (e : ℝ) (u w : sphere d) :
    supp e w-dot w.1 (supportPoint e u)=
      (1-dot w.1 u.1)*(1-e*f u)+e*f0 (w.1-u.1) := by
  unfold supp supportPoint
  rw [dot_add,dot_smul,dot_smul,dot_A]
  unfold f f0
  simp [Pi.sub_apply]
  ring

theorem supportPoint_mem {d : ℕ} {e : ℝ} (he : |e|<1/3) (u : sphere d) :
    supportPoint e u∈K d e := by
  intro w
  have hd : 0≤1-dot w.1 u.1 := by linarith [dot_unit_le w u]
  have hb : |f u|≤1 := by simpa [f,u.2] using f_bound u.1
  have hc : |e*f u|≤|e| := by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left hb (abs_nonneg e)
  have heq:=norm2_sub w.1 u.1
  rw [w.2,u.2] at heq
  have hf:=f_bound (w.1-u.1)
  have hf' : |e*f0 (w.1-u.1)|≤|e| *(2-2*dot w.1 u.1) := by
    rw [abs_mul]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith
  have h1 : (1-dot w.1 u.1)*(1-|e|) ≤ (1-dot w.1 u.1)*(1-e*f u) :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hc).2]) hd
  rw [← sub_nonneg,support_gap]
  nlinarith [(abs_le.mp hf').1,mul_nonneg hd (show 0≤1-3*|e| by linarith)]

theorem IsSupport {d : ℕ} {e : ℝ} (he : |e|<1/3) :
    ∀ u : sphere d, (∀ x∈K d e, dot u.1 x≤supp e u) ∧ ∃ x∈K d e,dot u.1 x=supp e u :=
  fun u=>⟨fun x hx=>hx u,supportPoint e u,supportPoint_mem he u,supportPoint_identity e u⟩

theorem continuous_dot {d : ℕ} (u : V d) : Continuous (dot u) := by unfold dot; fun_prop
theorem K_closed (d : ℕ) (e : ℝ) : IsClosed (K d e) := by
  have he : K d e=⋂ u : sphere d, {x | dot u.1 x≤supp e u} := by ext x; simp [K]
  rw [he]; exact isClosed_iInter fun u=>isClosed_le (continuous_dot _) continuous_const

theorem K_convex (d : ℕ) (e : ℝ) : Convex ℝ (K d e) := by
  intro x hx y hy a b ha hb hab
  intro u
  rw [dot_add,dot_smul,dot_smul]
  calc
    _ ≤ a*supp e u+b*supp e u := add_le_add (mul_le_mul_of_nonneg_left (hx u) ha) (mul_le_mul_of_nonneg_left (hy u) hb)
    _ = (a+b)*supp e u := by ring
    _ = _ := by rw [hab,one_mul]

theorem K_symm {d : ℕ} {e : ℝ} {x : V d} (hx : x∈K d e) : -x∈K d e := by
  intro u
  have hh:=hx (negU u)
  have he : dot (negU u).1 x = dot u.1 (-x) := by
    change dot (-u.1) x=dot u.1 (-x)
    rw [dot_comm (-u.1) x,dot_neg,dot_neg,dot_comm]
  have hs : supp e (negU u)=supp e u := by simp [supp,f,negU,f_even]
  rwa [he,hs] at hh

theorem K_coordinate_bound {d : ℕ} {e : ℝ} (he : |e|<1/3) {x : V d} (hx : x∈K d e) (j : Fin (d+2)) :
    -2≤x j ∧ x j≤2 := by
  have h1:=hx (U j)
  have h2:=hx (negU (U j))
  have h1': x j≤supp e (U j) := by simpa [U,dot_comm (basis j) x,dot_basis] using h1
  have h2': -x j≤supp e (negU (U j)) := by
    change dot (-basis j) x≤_ at h2
    rwa [dot_comm,dot_neg,dot_basis] at h2
  exact ⟨by linarith [(supp_bounds e (negU (U j))).2],by linarith [(supp_bounds e (U j)).2]⟩

theorem K_compact {d : ℕ} {e : ℝ} (he : |e|<1/3) : IsCompact (K d e) := by
  apply isCompact_Icc.of_isClosed_subset (K_closed d e)
  intro x hx
  change (fun _=>-2)≤x ∧ x≤(fun _=>2)
  exact ⟨fun j=>(K_coordinate_bound he hx j).1,fun j=>(K_coordinate_bound he hx j).2⟩

theorem unit_coord_abs {d : ℕ} (u : sphere d) (j : Fin (d+2)) : |u.1 j|≤1 := by
  have h:=sq_coord_le u.1 j
  rw [u.2] at h
  exact abs_le.2 ⟨by nlinarith,by nlinarith⟩

theorem K_originInterior {d : ℕ} {e : ℝ} (he : |e|<1/3) : (0:V d)∈interior (K d e) := by
  let δ : ℝ := (1-|e|)/(2*(d+2:ℝ))
  have hδ : 0<δ := by unfold δ; exact div_pos (by linarith) (by positivity)
  let S : Set (V d) := ⋂ j : Fin (d+2), {x| |x j|<δ}
  have hS : IsOpen S := isOpen_iInter_of_finite fun j=>isOpen_lt ((continuous_apply j).abs) continuous_const
  have h0 : (0:V d)∈S := by simp [S,hδ]
  apply mem_interior_iff_mem_nhds.2
  apply Filter.mem_of_superset (hS.mem_nhds h0)
  intro x hx u
  have hx' : ∀ j, |x j|<δ := by simpa [S] using hx
  have hh : dot u.1 x≤(d+2:ℝ)*δ := by
    unfold dot
    calc
      _ ≤ ∑ j : Fin (d+2), δ := by
        apply Finset.sum_le_sum; intro j _
        calc
          _ ≤ |u.1 j*x j| := le_abs_self _
          _ = |u.1 j| *|x j| := abs_mul _ _
          _ ≤ 1*δ := mul_le_mul (unit_coord_abs u j) (hx' j).le (abs_nonneg _) (by norm_num)
          _ = _ := one_mul _
      _ = _ := by simp
  have hdd : (d+2:ℝ)*δ=(1-|e|)/2 := by unfold δ; field_simp
  rw [hdd] at hh
  linarith [(supp_bounds e u).1]

def ConvexBody {d : ℕ} (S : Set (V d)) : Prop :=
  IsCompact S ∧ Convex ℝ S ∧ (0:V d)∈interior S

theorem K_body {d : ℕ} {e : ℝ} (he : |e|<1/3) : ConvexBody (K d e) :=
  ⟨K_compact he,K_convex d e,K_originInterior he⟩

-- Positivity of the actual tangential support tensor, expressed by its
-- quadratic form on the tangent hyperplane dot u w=0.
def tensorQuad {d : ℕ} (e : ℝ) (u : sphere d) (w : V d) :=
  (1-e*f u)*norm2 w+2*e*f0 w

theorem tensor_pos {d : ℕ} {e : ℝ} (he : |e|<1/3) (u : sphere d) {w : V d}
    (hw : norm2 w>0) : 0<tensorQuad e u w := by
  have hb : |f u|≤1 := by simpa [f,u.2] using f_bound u.1
  have hc : |e*f u|≤|e| := by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left hb (abs_nonneg e)
  have h1 : |e*f0 w|≤|e| *norm2 w := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (f_bound w) (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right (show 1-|e|≤1-e*f u by linarith [(abs_le.mp hc).2]) hw.le
  unfold tensorQuad
  nlinarith [(abs_le.mp h1).1,mul_pos (show 0<1-3*|e| by linarith) hw]

theorem f_meas {d : ℕ} [MeasurableSpace (sphere d)] (hcoord : ∀ j : Fin (d+2), Measurable (fun u : sphere d => u.1 j)) :
    Measurable (f (d:=d)) := by unfold f f0; exact ((hcoord 0).pow_const 2).sub ((hcoord 1).pow_const 2)
theorem g_meas {d : ℕ} [MeasurableSpace (sphere d)] (hcoord : ∀ j : Fin (d+2), Measurable (fun u : sphere d => u.1 j)) :
    Measurable (g (d:=d)) := by unfold g g0; exact ((hcoord 0).pow_const 2).add ((hcoord 1).pow_const 2)

#print axioms MF.IsSupport
#print axioms MF.K_body
#print axioms MF.K_symm
#print axioms MF.tensor_pos

import Geometry
import RankTwo
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
noncomputable section
namespace MF
open MeasureTheory Set Filter Finset Polynomial
open scoped Topology BigOperators
def project {d : ℕ} (u : sphere d) (w : V d) : V d := w-dot u.1 w • u.1
theorem project_dot {d : ℕ} (u : sphere d) (w : V d) :
    dot u.1 (project u w)=0 := by
  unfold project; rw [dot_sub,dot_smul,dot_self,u.2]; ring
theorem dot_project {d : ℕ} (u : sphere d) (w z : V d) :
    dot w (project u z)=dot w z-dot u.1 z*dot w u.1 := by unfold project; rw [dot_sub,dot_smul]
theorem dot_project_project {d : ℕ} (u : sphere d) (w z : V d) :
    dot (project u w) (project u z)=dot w z-dot u.1 w*dot u.1 z := by
  rw [dot_comm (project u w) (project u z),dot_project,dot_comm (project u z) u.1,project_dot,mul_zero,sub_zero,
      dot_comm (project u z) w,dot_project,
      dot_comm w u.1]
  ring

def aProj {d : ℕ} (u : sphere d) := project u (basis 0)
def bProj {d : ℕ} (u : sphere d) := project u (basis 1)
theorem gram_a {d : ℕ} (u : sphere d) : dot (aProj u) (aProj u)=1-u.1 0^2 := by
  unfold aProj; rw [dot_project_project,dot_self,norm2_basis,dot_basis]; ring
theorem gram_b {d : ℕ} (u : sphere d) : dot (bProj u) (bProj u)=1-u.1 1^2 := by
  unfold bProj; rw [dot_project_project,dot_self,norm2_basis,dot_basis]; ring
theorem gram_ab {d : ℕ} (u : sphere d) : dot (aProj u) (bProj u)=-(u.1 0*u.1 1) := by
  unfold aProj bProj; rw [dot_project_project,dot_basis,dot_basis,dot_basis]
  simp [basis,Fin.zero_ne_one]
theorem gram_trace {d : ℕ} (u : sphere d) : dot (aProj u) (aProj u)-dot (bProj u) (bProj u)= -f u := by
  rw [gram_a,gram_b]; unfold f f0; ring
theorem gram_det {d : ℕ} (u : sphere d) :
    dot (aProj u) (aProj u)*dot (bProj u) (bProj u)-dot (aProj u) (bProj u)^2=1-g u := by
  rw [gram_a,gram_b,gram_ab]; unfold g g0; ring
theorem tangent_coord_a {d : ℕ} (u : sphere d) (w : V d) (hw : dot u.1 w=0) :
    dot w (aProj u)=w 0 := by
  unfold aProj; rw [dot_project,dot_basis,dot_comm w u.1,hw,mul_zero,sub_zero]
theorem tangent_coord_b {d : ℕ} (u : sphere d) (w : V d) (hw : dot u.1 w=0) :
    dot w (bProj u)=w 1 := by
  unfold bProj; rw [dot_project,dot_basis,dot_comm w u.1,hw,mul_zero,sub_zero]

-- Parseval for an orthonormal tangent frame and its existence in Euclidean space.
structure TangentFrame {d : ℕ} (u : sphere d) where
  vec : Fin (d+1)→V d
  tangent : ∀ j, dot u.1 (vec j)=0
  orth : ∀ j l, dot (vec j) (vec l)=(if j=l then 1 else 0)
  parseval : ∀ w z : V d, dot u.1 w=0 → dot u.1 z=0 →
    (∑ j, dot (vec j) w * dot (vec j) z)=dot w z
def FrameExistence : Prop := ∀ d (u : sphere d), Nonempty (TangentFrame u)

def ca {d : ℕ} {u : sphere d} (t : TangentFrame u) : Fin (d+1)→ℝ := fun j=>dot (t.vec j) (aProj u)
def cb {d : ℕ} {u : sphere d} (t : TangentFrame u) : Fin (d+1)→ℝ := fun j=>dot (t.vec j) (bProj u)
def gram {N : ℕ} (a b : Fin N→ℝ) := ∑ j, a j*b j

theorem ca_gram {d : ℕ} {u : sphere d} (t : TangentFrame u) :
    gram (ca t) (ca t)=dot (aProj u) (aProj u) := t.parseval _ _ (project_dot _ _) (project_dot _ _)
theorem cb_gram {d : ℕ} {u : sphere d} (t : TangentFrame u) :
    gram (cb t) (cb t)=dot (bProj u) (bProj u) := t.parseval _ _ (project_dot _ _) (project_dot _ _)
theorem cab_gram {d : ℕ} {u : sphere d} (t : TangentFrame u) :
    gram (ca t) (cb t)=dot (aProj u) (bProj u) := t.parseval _ _ (project_dot _ _) (project_dot _ _)

-- General standard Sylvester rank-two determinant identity, including N=1.
def rankMatrix (N : ℕ) (u b : ℝ) (a c : Fin N→ℝ) : Matrix (Fin N) (Fin N) ℝ[X] :=
  fun j l=> (if j=l then 1+C u*Polynomial.X else 0)+C (b*(a j*a l-c j*c l))*Polynomial.X
def SylvesterRankTwo : Prop :=
  ∀ (N : ℕ), 2≤N → ∀ (u b : ℝ) (a c : Fin N→ℝ),
    (rankMatrix N u b a c).det=rankPoly N u b (gram a a-gram c c) (gram a a*gram c c-gram a c^2)

def HessianMatrix {d : ℕ} {u : sphere d} (t : TangentFrame u) (e : ℝ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  fun j l=>(1-e*f u)*(if j=l then 1 else 0)+2*e*(t.vec j 0*t.vec l 0-t.vec j 1*t.vec l 1)
def HessianDet {d : ℕ} {u : sphere d} (t : TangentFrame u) (e : ℝ) : ℝ[X] :=
  Matrix.det (fun j l : Fin (d+1) => (if j=l then 1 else 0)+C (HessianMatrix t e j l)*Polynomial.X)

theorem hessian_matrix_rank {d : ℕ} {u : sphere d} (t : TangentFrame u) (e : ℝ) :
    (fun j l : Fin (d+1) => (if j=l then 1 else 0)+C (HessianMatrix t e j l)*Polynomial.X) =
    rankMatrix (d+1) (1-e*f u) (2*e) (ca t) (cb t) := by
  funext j l
  unfold HessianMatrix rankMatrix ca cb
  rw [tangent_coord_a u _ (t.tangent j),tangent_coord_b u _ (t.tangent j),
    tangent_coord_a u _ (t.tangent l),tangent_coord_b u _ (t.tangent l)]
  by_cases hh : j=l <;> simp [hh,map_add,map_mul] <;> ring

theorem mixed_rank {d : ℕ} (sy : SylvesterRankTwo) (hd : 1≤d) {u : sphere d} (t : TangentFrame u)
    (k : ℕ) (hk : k≤d+1) (e : ℝ) :
    (HessianDet t e).coeff k/((d+1).choose k:ℝ)=F (d+1) k f g e u := by
  unfold HessianDet
  rw [hessian_matrix_rank,sy (d+1) (by omega),ca_gram,cb_gram,cab_gram,gram_trace,gram_det]
  exact rank_density _ _ hk f g e u

theorem mixed_zero {d : ℕ} {u : sphere d} (t : TangentFrame u) (e : ℝ) :
    (HessianDet t e).coeff 0=1 := by
  unfold HessianDet
  let M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ[X] :=
    fun j l => (if j=l then 1 else 0)+C (HessianMatrix t e j l)*Polynomial.X
  change M.det.coeff 0=1
  have he : (evalRingHom (0:ℝ)).mapMatrix M = 1 := by
    ext j l
    change eval (0:ℝ) (M j l) = (1:Matrix (Fin (d+1)) (Fin (d+1)) ℝ) j l
    by_cases hj : j=l <;> simp [M,hj,Matrix.one_apply]
  have hh := (evalRingHom (0:ℝ)).map_det M
  rw [he,Matrix.det_one] at hh
  rw [coeff_zero_eq_eval_zero]; exact hh

#print axioms MF.gram_det
#print axioms MF.mixed_rank
#print axioms MF.mixed_zero

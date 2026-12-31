import Normed
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

noncomputable section
open scoped BigOperators
open Matrix Finset
namespace Lassak

lemma coordinate_expansion {n:ℕ}(x:Vec n):
    (∑ i:Fin n,x i • coord i)=x:=by
  funext k
  change (∑ i:Fin n,(fun j:Fin n=>x i*coord i j)) k=x k
  rw [Finset.sum_apply]
  simp [coord,mul_ite]

/-- Matrix of the linear map on homogeneous row vectors, acting as the
identity on the first coordinate and T on the remaining coordinates. -/
def homogeneousLinear {n:ℕ}(T:Vec n ≃ₗ[ℝ] Vec n):Matrix (Ix n) (Ix n) ℝ :=
  Matrix.of (fun i j=>Fin.cases (Fin.cases 1 (fun _=>0) j)
    (fun k=>Fin.cases 0 (fun l=>T (coord k) l) j) i)

lemma hom_linear {n:ℕ}(T:Vec n ≃ₗ[ℝ] Vec n)(v:Vertices n):
    hom (T ∘ v)=(hom v)*homogeneousLinear T:=by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun k=>?_) j
  · simp [homogeneousLinear]
  · change T (v i) k=1*0+∑ l:Fin n,v i l*T (coord l) k
    simp only [mul_zero,zero_add]
    have H:=congrFun (congrArg T (coordinate_expansion (v i))) k
    rw [map_sum] at H
    simp only [map_smul] at H
    change (∑ l:Fin n,(fun j:Fin n=>v i l*T (coord l) j)) k=T (v i) k at H
    rw [Finset.sum_apply] at H
    exact H.symm

def basisSimplex (n:ℕ):Vertices n:=fun i=>Fin.cases 0 coord i
lemma basis_simplex_det (n:ℕ):(hom (basisSimplex n)).det=1:=by
  rw [det_head_row _ (by intro i; rfl)]
  have he:minorZero (hom (basisSimplex n))=1:=by
    ext i j
    simp [minorZero,Matrix.submatrix,basisSimplex,coord,Matrix.one_apply]
  rw [hom_zero,he,Matrix.det_one,mul_one]

lemma homogeneous_det_ne_zero {n:ℕ}(T:Vec n ≃ₗ[ℝ] Vec n):
    (homogeneousLinear T).det≠0:=by
  intro h
  have E:T ∘ (T.symm ∘ basisSimplex n)=basisSimplex n:=by funext i; simp
  have H:=congrArg Matrix.det (hom_linear T (T.symm ∘ basisSimplex n))
  rw [E,basis_simplex_det,Matrix.det_mul,h,mul_zero] at H
  norm_num at H

/-- All coordinate systems scale simplex determinant volumes by one
strictly positive constant independent of the chosen vertices. -/
theorem coordinate_volume_factor {n:ℕ}(T:Vec n ≃ₗ[ℝ] Vec n):
    ∃ c:ℝ,0<c ∧ ∀ v:Vertices n,volumeDet (T ∘ v)=c*volumeDet v:=by
  refine ⟨|(homogeneousLinear T).det|,abs_pos.mpr (homogeneous_det_ne_zero T),?_⟩
  intro v
  unfold volumeDet
  rw [hom_linear,Matrix.det_mul,abs_mul,mul_comm]

/-- The geometric maximum is independent of every chosen linear basis. -/
theorem norm_maximal_coordinates {n:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (L M:E ≃ₗ[ℝ] Vec n)(v:Ix n→E):
    MaximalInNorm L v ↔ MaximalInNorm M v:=by
  let T:=L.symm.trans M
  obtain ⟨c,hc,H⟩:=coordinate_volume_factor T
  have he (w:Ix n→E):volumeDet (M ∘ w)=c*volumeDet (L ∘ w):=by
    have E:M ∘ w=T ∘ (L ∘ w):=by funext i; simp [T]
    rw [E,H]
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro w hw
    rw [he,he]
    exact mul_le_mul_of_nonneg_left (h.2 w hw) hc.le
  · intro h
    refine ⟨h.1,?_⟩
    intro w hw
    apply le_of_mul_le_mul_left _ hc
    rw [←he,←he]
    exact h.2 w hw

def simplexVolume {n:ℕ}(v:Vertices n):ℝ:=volumeDet v/(n.factorial:ℝ)

theorem maximal_ordinary_volume {n:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (L:E ≃ₗ[ℝ] Vec n)(v:Ix n→E):
    MaximalInNorm L v ↔
      (∀ i,‖v i‖≤1) ∧ ∀ w:Ix n→E,(∀ i,‖w i‖≤1)→simplexVolume (L ∘ w)≤simplexVolume (L ∘ v):=by
  unfold MaximalInNorm simplexVolume
  have hf:0<(n.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos n
  simp only [div_le_div_iff_of_pos_right hf]

#print axioms coordinate_volume_factor
#print axioms norm_maximal_coordinates
#print axioms maximal_ordinary_volume
end Lassak

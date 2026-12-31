import BodyQuality
import Translation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
noncomputable section
namespace MF
open MeasureTheory Set Filter Finset Polynomial
open scoped Topology BigOperators

-- A genuine great circle on the unit sphere; both endpoints of the frame
-- are unit and perpendicular. This identifies the directional spherical
-- Hessian by actual second derivatives.
def arcV {d : ℕ} (u w : sphere d) (t : ℝ) : V d := Real.cos t • u.1+Real.sin t • w.1
theorem norm2_arc {d : ℕ} (u w : sphere d) (hw : dot u.1 w.1=0) (t : ℝ) :
    norm2 (arcV u w t)=1 := by
  have hh : norm2 (arcV u w t)=Real.cos t^2*norm2 u.1+Real.sin t^2*norm2 w.1+
      (2*Real.cos t*Real.sin t)*dot u.1 w.1 := by
    unfold arcV norm2 dot
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  rw [hh,u.2,w.2,hw,mul_zero,add_zero,mul_one,mul_one]
  linarith [Real.sin_sq_add_cos_sq t]
def arcU {d : ℕ} (u w : sphere d) (hw : dot u.1 w.1=0) (t : ℝ) : sphere d :=
  ⟨arcV u w t,norm2_arc u w hw t⟩

-- Exact general scalar restriction of a quadratic polynomial to a great circle.
def arcPoly (c A B C D E : ℝ) (t : ℝ) :=
  c+A*Real.cos t+B*Real.sin t+C*(Real.cos t)^2+D*(Real.cos t*Real.sin t)+E*(Real.sin t)^2
def arcD (A B C D E : ℝ) (t : ℝ) :=
  A*(-Real.sin t)+B*Real.cos t+C*(2*Real.cos t*(-Real.sin t))+
  D*((-Real.sin t)*Real.sin t+Real.cos t*Real.cos t)+E*(2*Real.sin t*Real.cos t)
theorem arc_first (c A B C D E t : ℝ) :
    HasDerivAt (arcPoly c A B C D E) (arcD A B C D E t) t := by
  have hc:=Real.hasDerivAt_cos t
  have hs:=Real.hasDerivAt_sin t
  have h0 := hasDerivAt_const t c
  have h1 := hc.const_mul A
  have h2 := hs.const_mul B
  have h3 := (hc.pow 2).const_mul C
  have h4 := (hc.mul hs).const_mul D
  have h5 := (hs.pow 2).const_mul E
  have hh:=((((h0.add h1).add h2).add h3).add h4).add h5
  change HasDerivAt (arcPoly c A B C D E)
    (0+A*(-Real.sin t)+B*Real.cos t+C*(2*Real.cos t^1*(-Real.sin t))+
      D*((-Real.sin t)*Real.sin t+Real.cos t*Real.cos t)+E*(2*Real.sin t^1*Real.cos t)) t at hh
  have he : 0+A*(-Real.sin t)+B*Real.cos t+C*(2*Real.cos t^1*(-Real.sin t))+
      D*((-Real.sin t)*Real.sin t+Real.cos t*Real.cos t)+E*(2*Real.sin t^1*Real.cos t)=arcD A B C D E t := by unfold arcD; ring
  rwa [he] at hh

theorem arc_second (c A B C D E : ℝ) :
    deriv (deriv (arcPoly c A B C D E)) 0 = -A-2*C+2*E := by
  have hh : deriv (arcPoly c A B C D E)=arcD A B C D E := funext (fun t=>(arc_first c A B C D E t).deriv)
  rw [hh]
  have hc:=Real.hasDerivAt_cos (0:ℝ)
  have hs:=Real.hasDerivAt_sin (0:ℝ)
  have h1 := hs.neg.const_mul A
  have h2 := hc.const_mul B
  have h3 := ((hc.const_mul 2).mul hs.neg).const_mul C
  have h4 := ((hs.neg.mul hs).add (hc.mul hc)).const_mul D
  have h5 := ((hs.const_mul 2).mul hc).const_mul E
  have h := ((((h1.add h2).add h3).add h4).add h5).deriv
  convert h using 1
  · unfold arcD; rfl
  · norm_num [Real.sin_zero,Real.cos_zero]
    ring

theorem supp_arc {d : ℕ} (e : ℝ) (u w : sphere d) (hw : dot u.1 w.1=0) :
    (fun t=>supp e (arcU u w hw t))=
      arcPoly 1 0 0 (e*f u) (2*e*(u.1 0*w.1 0-u.1 1*w.1 1)) (e*f w) := by
  funext t
  unfold supp f f0 arcU arcV arcPoly
  simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem support_curvature_along_unit {d : ℕ} (e : ℝ) (u w : sphere d) (hw : dot u.1 w.1=0) :
    deriv (deriv (fun t=>supp e (arcU u w hw t))) 0+supp e u=tensorQuad e u w.1 := by
  rw [supp_arc,arc_second]
  unfold supp tensorQuad
  rw [w.2]
  change -0-2*(e*f u)+2*(e*f w)+(1+e*f u)=(1-e*f u)*1+2*e*f w
  ring

theorem tH_arc {d : ℕ} (e : ℝ) (u w : sphere d) (hw : dot u.1 w.1=0) :
    (fun t=>tH e (arcU u w hw t))=arcPoly 1 (e*u.1 0) (e*w.1 0) 0 0 0 := by
  funext t
  unfold tH arcU arcV arcPoly
  simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
theorem translated_curvature_along_unit {d : ℕ} (e : ℝ) (u w : sphere d) (hw : dot u.1 w.1=0) :
    deriv (deriv (fun t=>tH e (arcU u w hw t))) 0+tH e u=1 := by
  rw [tH_arc,arc_second]; unfold tH; ring

-- The bilinear form of the spherical Hessian plus support times identity,
-- obtained from the directional quadratic form above by polarization.
def tensorBil {d : ℕ} (e : ℝ) (u : sphere d) (w z : V d) :=
  (1-e*f u)*dot w z+2*e*(w 0*z 0-w 1*z 1)
theorem tensorBil_self {d : ℕ} (e : ℝ) (u : sphere d) (w : V d) :
    tensorBil e u w w=tensorQuad e u w := by unfold tensorBil tensorQuad f0; rw [dot_self]; ring
theorem tensorBil_frame {d : ℕ} (e : ℝ) {u : sphere d} (t : TangentFrame u) (j l : Fin (d+1)) :
    tensorBil e u (t.vec j) (t.vec l)=HessianMatrix t e j l := by
  unfold tensorBil HessianMatrix; rw [t.orth]
theorem tensorBil_symm {d : ℕ} (e : ℝ) (u : sphere d) (w z : V d) :
    tensorBil e u w z=tensorBil e u z w := by unfold tensorBil; rw [dot_comm w z]; ring
theorem tensorBil_add {d : ℕ} (e : ℝ) (u : sphere d) (w z y : V d) :
    tensorBil e u w (z+y)=tensorBil e u w z+tensorBil e u w y := by
  unfold tensorBil; rw [dot_add]; simp [Pi.add_apply]; ring
theorem tensorBil_smul {d : ℕ} (e : ℝ) (u : sphere d) (w z : V d) (a : ℝ) :
    tensorBil e u w (a•z)=a*tensorBil e u w z := by
  unfold tensorBil; rw [dot_smul]; simp [Pi.smul_apply,smul_eq_mul]; ring

-- Polynomial support is C∞ in the ambient coordinate chart.
theorem smooth_supp_extension (d : ℕ) (e : ℝ) :
    ContDiff ℝ ⊤ (fun x : V d=>1+e*f0 x) := by
  unfold f0
  exact contDiff_const.add (contDiff_const.mul (((contDiff_apply ℝ ℝ 0).pow 2).sub ((contDiff_apply ℝ ℝ 1).pow 2)))
theorem smooth_tH_extension (d : ℕ) (e : ℝ) :
    ContDiff ℝ ⊤ (fun x : V d=>1+e*x 0) := by
  exact contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ 0))

-- For a translate of the unit ball the actual curvature tensor is I.
def translatedDet (d : ℕ) : ℝ[X] :=
  Matrix.det (fun j l : Fin (d+1)=>
    if j=l then 1+Polynomial.X else 0)
theorem translated_det (d : ℕ) : translatedDet d=lp (d+1) 1 := by
  unfold translatedDet lp
  have hh : (fun j l : Fin (d+1)=>if j=l then (1:ℝ[X])+Polynomial.X else 0) =
      Matrix.diagonal (fun _ : Fin (d+1)=>(1:ℝ[X])+Polynomial.X) := by
    ext j l; simp [Matrix.diagonal_apply]
  rw [hh,Matrix.det_diagonal]
  simp
theorem translated_density (d k : ℕ) (hk : k≤d+1) :
    (translatedDet d).coeff k/((d+1).choose k:ℝ)=1 := by
  rw [translated_det,lp_coeff _ _ _ hk]
  have hn : ((d+1).choose k:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  simp [hn]

#print axioms MF.support_curvature_along_unit
#print axioms MF.translated_curvature_along_unit
#print axioms MF.tensorBil_frame
#print axioms MF.smooth_supp_extension
#print axioms MF.translated_density

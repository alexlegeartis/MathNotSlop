import Minimal
import Mathlib.Analysis.Real.Sqrt
open scoped ENNReal BigOperators
open Set MeasureTheory Function
namespace CoverHart
noncomputable section

theorem sum_three (p : Fin 3→ℝ) : ∑i,p i=p 0+p 1+p 2 := by
  simp [Fin.sum_univ_succ]; ring

/-- All triples, not necessarily distinct, have a positive semidefinite
two-vector Gram form under conditional negative definiteness. -/
theorem triple_gram {X : Type} {L : Loss X} (h : NegDef L) (a b c : X) (x y : ℝ) :
    0≤L a b*x^2+L a c*y^2+(L a b+L a c-L b c)*x*y := by
  let z : Fin 3→X := fun i=>if i=0 then a else if i=1 then b else c
  let p : Fin 3→ℝ := fun i=>if i=0 then -x-y else if i=1 then x else y
  have hp : ∑i,p i=0 := by
    rw [sum_three]
    simp (disch := decide) [p]
    ring
  have H := h.2.2.2 (Fin 3) z p hp
  simp_rw [sum_three] at H
  simp (disch := decide) [z,p,h.2.1 a,h.2.1 b,h.2.1 c,h.2.2.1 b a,h.2.2.1 c a,h.2.2.1 c b] at H
  nlinarith only [H]

def sqDistance (u v : ℝ×ℝ) : ℝ := (u.1-v.1)^2+(u.2-v.2)^2

/-- Explicit Euclidean realization in the ordinary two-dimensional
coordinate plane of the three distances encoded by a PSD two-vector Gram form. -/
theorem gram_realize (A B C : ℝ) (hA : 0≤A) (hB : 0≤B)
    (h : ∀x y : ℝ,0≤A*x^2+B*y^2+(A+B-C)*x*y) :
    ∃u v : ℝ×ℝ,sqDistance (0,0) u=A ∧ sqDistance (0,0) v=B ∧ sqDistance u v=C := by
  let H := (A+B-C)/2
  have hg (x y : ℝ) : 0≤A*x^2+B*y^2+2*H*x*y := by dsimp [H]; nlinarith only [h x y]
  by_cases hz : A=0
  · have hH : H=0 := by
      by_contra hne
      have hh := hg (-(B+1)/(2*H)) 1
      have he : 2*H*(-(B+1)/(2*H))= -(B+1) := by field_simp [hne]
      rw [hz,zero_mul,zero_add,he,mul_one] at hh
      norm_num at hh
    have hc : C=B := by dsimp [H] at hH; linarith
    refine ⟨(0,0),(Real.sqrt B,0),?_,?_,?_⟩
    · simp [sqDistance,hz]
    · simp [sqDistance,Real.sq_sqrt hB]
    · simp [sqDistance,Real.sq_sqrt hB,hc]
  · have hAp : 0<A := lt_of_le_of_ne hA (Ne.symm hz)
    let u := Real.sqrt A
    have hu : 0<u := Real.sqrt_pos.2 hAp
    have hu2 : u^2=A := Real.sq_sqrt hA
    let s := H/u
    have hs2 : s^2=H^2/A := by dsimp [s]; rw [div_pow,hu2]
    have hus : u*s=H := by dsimp [s]; field_simp [hu.ne']
    have hD : 0≤B-s^2 := by
      rw [hs2]
      calc
        0≤A*(-H/A)^2+B*(1:ℝ)^2+2*H*(-H/A)*1 := hg _ _
        _ = _ := by field_simp [hz]; ring
    let t := Real.sqrt (B-s^2)
    have ht2 : t^2=B-s^2 := Real.sq_sqrt hD
    refine ⟨(u,0),(s,t),?_,?_,?_⟩
    · simp [sqDistance,hu2]
    · change (0-s)^2+(0-t)^2=B
      nlinarith only [ht2]
    · change (u-s)^2+(0-t)^2=C
      have he : 2*H=A+B-C := by dsimp [H]; ring
      nlinarith only [hu2,ht2,hus,he]

theorem triangle_realize {X : Type} {L : Loss X} (h : NegDef L) (a b c : X) :
    ∃u v : ℝ×ℝ,sqDistance (0,0) u=L a b ∧ sqDistance (0,0) v=L a c ∧ sqDistance u v=L b c :=
  gram_realize _ _ _ (h.1 a b) (h.1 a c) (triple_gram h a b c)

/-- Squared distances in a two-dimensional Euclidean realization obey
the square-root triangle inequality, proved by the two-vector Gram determinant. -/
theorem sqrt_triangle_origin (u v : ℝ×ℝ) :
    Real.sqrt (sqDistance u v) ≤ Real.sqrt (sqDistance (0,0) u)+Real.sqrt (sqDistance (0,0) v) := by
  let A:=sqDistance (0,0) u
  let B:=sqDistance (0,0) v
  let D:=u.1*v.1+u.2*v.2
  have hA : 0≤A := by dsimp [A,sqDistance]; positivity
  have hB : 0≤B := by dsimp [B,sqDistance]; positivity
  have hC : sqDistance u v=A+B-2*D := by dsimp [A,B,D,sqDistance]; ring
  have hdet : D^2≤A*B := by
    dsimp [D,A,B,sqDistance]
    nlinarith only [sq_nonneg (u.1*v.2-u.2*v.1)]
  have hs : (Real.sqrt A * Real.sqrt B)^2=A*B := by rw [mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB]
  have hlow : -(Real.sqrt A*Real.sqrt B)≤D := by
    by_contra! h
    have hlt : Real.sqrt A*Real.sqrt B < -D := by linarith
    have hnn : 0≤Real.sqrt A*Real.sqrt B := by positivity
    have hh := (sq_lt_sq₀ hnn (hnn.trans hlt.le)).2 hlt
    rw [hs,neg_sq] at hh
    linarith
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity,?_⟩
  rw [hC]
  nlinarith only [hlow,Real.sq_sqrt hA,Real.sq_sqrt hB]

theorem sqrt_triangle_negDef {X : Type} {L : Loss X} (h : NegDef L) (a b c : X) :
    Real.sqrt (L b c)≤Real.sqrt (L a b)+Real.sqrt (L a c) := by
  obtain ⟨u,v,hu,hv,huv⟩ := triangle_realize h a b c
  simpa only [hu,hv,huv] using sqrt_triangle_origin u v

/-- Three-point version of the Euclidean representation in the printed note. -/
theorem three_point_euclidean {L : Loss (Fin 3)} (h : CoverHartClass L) :
    ∃f : Fin 3→ℝ×ℝ,∀i j,sqDistance (f i) (f j)=L i j := by
  have hN := small_actual_CND h (by decide)
  obtain ⟨u,v,hu,hv,huv⟩ := triangle_realize hN 0 1 2
  let f : Fin 3→ℝ×ℝ := fun i=>if i=0 then (0,0) else if i=1 then u else v
  refine ⟨f,fun i j=>?_⟩
  have hsq (a b : ℝ×ℝ) : sqDistance a b=sqDistance b a := by unfold sqDistance; ring
  fin_cases i <;> fin_cases j <;> change sqDistance (f _) (f _)=L _ _
  · simp [f,sqDistance,hN.2.1 0]
  · simpa [f] using hu
  · simpa [f] using hv
  · simpa [f,hsq u (0,0),hN.2.2.1 1 0] using hu
  · simp [f,sqDistance,hN.2.1 1]
  · simpa [f] using huv
  · simpa [f,hsq v (0,0),hN.2.2.1 2 0] using hv
  · simpa [f,hsq v u,hN.2.2.1 2 1] using huv
  · simp [f,sqDistance,hN.2.1 2]
end
end CoverHart

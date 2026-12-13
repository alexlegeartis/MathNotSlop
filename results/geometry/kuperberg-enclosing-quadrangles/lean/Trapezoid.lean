import PlaneXY
import PlanarArea

namespace OSP.Kuperberg
open MeasureTheory Set KuperbergQuadrilateral

def trapezoid (A s : ℝ) : Set XY :=
  convexHull ℝ ({((0,0):XY),(0,1),(A-s,1),(A,0)} : Set XY)

theorem mem_trapezoid {A s u v : ℝ} (hA : 0<A) (hB : 0<A-s)
    (hu : 0≤u) (hv0 : 0≤v) (hv1 : v≤1) (hs : u+s*v≤A) :
    ((u,v):XY) ∈ trapezoid A s := by
  let w := A-s*v
  have hw : 0<w := by
    have e : w = (1-v)*A+v*(A-s) := by dsimp [w]; ring
    rw [e]
    by_cases q : v=1
    · simpa [q] using hB
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [lt_of_le_of_ne hv1 q]) hA)
        (mul_nonneg hv0 hB.le)
  let f := u/w
  have hf0 : 0≤f := div_nonneg hu hw.le
  have hf1 : f≤1 := (div_le_iff₀ hw).2 (by dsimp [w]; linarith)
  have he : f*w=u := div_mul_cancel₀ _ hw.ne'
  unfold trapezoid
  apply (mem_convexHull_quad_iff _ _ _ _ _).mpr
  refine ⟨(1-f)*(1-v),(1-f)*v,f*v,f*(1-v),by positivity,by positivity,by positivity,by positivity,
    by ring,?_⟩
  ext
  · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    dsimp [w] at he
    linear_combination -he
  · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    ring

theorem volume_trapezoid {A s : ℝ} (hA : 0<A) (hB : 0<A-s) :
    volume (trapezoid A s) = ENNReal.ofReal (A-s/2) := by
  unfold trapezoid
  have hh := volume_quad_of_crossing
      (v₁ := ((0,0):XY)) (v₂ := (0,1)) (v₃ := (A-s,1)) (v₄ := (A,0))
      (by simp [det2]; linarith) (by simp [det2]; linarith)
      (by simpa [det2] using hA) (by simp [det2]; linarith)
  rw [hh]
  congr 1
  unfold quadArea triArea det2
  simp only [Prod.fst_sub,Prod.snd_sub]
  ring_nf
  simp [abs_neg,abs_of_pos hA,abs_of_neg (show -A+s<0 by linarith)]
  ring
#print axioms mem_trapezoid
#print axioms volume_trapezoid
end OSP.Kuperberg

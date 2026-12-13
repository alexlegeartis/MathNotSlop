import PlaneXY
import PlanarArea

namespace OSP.Kuperberg
open MeasureTheory Set KuperbergQuadrilateral

def corner (A B X Y : ℝ) : Set XY :=
  convexHull ℝ ({((0,0):XY),(0,B),(X,Y),(A,0)} : Set XY)

theorem mem_corner {A B X Y α β u v : ℝ}
    (hA : 0<A) (hB : 0<B) (hX : 0<X) (hY : 0<Y)
    (hx : X+α*Y=A) (hy : Y+β*X=B)
    (hu : 0≤u) (hv : 0≤v)
    (ha : u+α*v≤A) (hb : v+β*u≤B) :
    ((u,v):XY) ∈ corner A B X Y := by
  unfold corner
  apply (mem_convexHull_quad_iff _ _ _ _ _).mpr
  by_cases h : X*v ≤ Y*u
  · let c := v/Y
    let d := (u-c*X)/A
    have hc : 0≤c := div_nonneg hv hY.le
    have e : c*Y=v := div_mul_cancel₀ _ hY.ne'
    have ed : d*A=u-c*X := div_mul_cancel₀ _ hA.ne'
    have hh := (div_le_iff₀ hY).mpr (show v*X≤u*Y by nlinarith only [h])
    have hn : c*X≤u := by dsimp [c]; rw [div_mul_eq_mul_div]; exact hh
    have hd : 0≤d := div_nonneg (sub_nonneg.mpr hn) hA.le
    have H : (c+d)*A=u+α*v := by
      calc
        _ = c*A+d*A := by ring
        _ = c*(X+α*Y)+(u-c*X) := by rw [ed, hx]
        _ = u+α*(c*Y) := by ring
        _ = _ := by rw [e]
    have hs : c+d≤1 := by
      by_contra! q
      nlinarith only [H,ha,mul_pos hA (sub_pos.mpr q)]
    refine ⟨1-c-d,0,c,d,by linarith,le_refl _,hc,hd,by ring,?_⟩
    ext
    · simp [smul_eq_mul]; linarith only [ed]
    · simpa [smul_eq_mul] using e.symm
  · let c := u/X
    let d := (v-c*Y)/B
    have hc : 0≤c := div_nonneg hu hX.le
    have e : c*X=u := div_mul_cancel₀ _ hX.ne'
    have ed : d*B=v-c*Y := div_mul_cancel₀ _ hB.ne'
    have hh := (div_le_iff₀ hX).mpr (show u*Y≤v*X by nlinarith only [le_of_not_ge h])
    have hn : c*Y≤v := by dsimp [c]; rw [div_mul_eq_mul_div]; exact hh
    have hd : 0≤d := div_nonneg (sub_nonneg.mpr hn) hB.le
    have H : (c+d)*B=v+β*u := by
      calc
        _ = c*B+d*B := by ring
        _ = c*(Y+β*X)+(v-c*Y) := by rw [ed,hy]
        _ = v+β*(c*X) := by ring
        _ = _ := by rw [e]
    have hs : c+d≤1 := by
      by_contra! q
      nlinarith only [H,hb,mul_pos hB (sub_pos.mpr q)]
    refine ⟨1-c-d,d,c,0,by linarith,hd,hc,le_refl _,by ring,?_⟩
    ext
    · simpa [smul_eq_mul] using e.symm
    · simp [smul_eq_mul]; linarith only [ed]

theorem volume_corner {A B X Y α β : ℝ}
    (hA : 0<A) (hB : 0<B) (hX : 0<X) (hY : 0<Y)
    (hx : X+α*Y=A) (hy : Y+β*X=B) (hd : α*β<1) :
    volume (corner A B X Y) = ENNReal.ofReal ((B*X+A*Y)/2) := by
  have ee : B*X+A*Y-A*B=(1-α*β)*X*Y := by rw [←hx,←hy]; ring
  have hpos : 0<B*X+A*Y-A*B := by rw [ee]; positivity
  unfold corner
  have hh := volume_quad_of_crossing
      (v₁ := ((0,0):XY)) (v₂ := (0,B)) (v₃ := (X,Y)) (v₄ := (A,0))
      (by simp [det2]; nlinarith only [hpos])
      (by simp [det2]; positivity)
      (by simp [det2]; positivity)
      (by simp [det2]; positivity)
  rw [hh]
  congr 1
  unfold quadArea triArea det2
  simp only [Prod.fst_sub,Prod.snd_sub]
  ring_nf
  have hneg : -(Y*A)-B*X+B*A < 0 := by linarith only [hpos]
  simp [abs_neg,abs_of_pos hA,abs_of_pos hB,abs_of_pos hY,
    abs_of_pos (mul_pos hB hX)]
  rw [abs_of_neg hneg]
  ring
#print axioms mem_corner
#print axioms volume_corner
end OSP.Kuperberg

import Corner
import Tilts

namespace OSP.Kuperberg
open MeasureTheory Set

theorem corner_realizes_area {K : Set XY} {s p q A B X Y : ℝ}
    (hs : s^2=1) (hp : 0≤p) (hq : 0≤q)
    (hA : 0<A) (hB : 0<B) (hX : 0<X) (hY : 0<Y)
    (hx : X+(s*p)*Y=A) (hy : Y+(-s*q)*X=B)
    (hK : ∀ z ∈ K, 0≤z.1 ∧ 0≤z.2 ∧ z.1+(s*p)*z.2≤A ∧ z.2+(-s*q)*z.1≤B) :
    K ⊆ corner A B X Y ∧ volume (corner A B X Y) = ENNReal.ofReal (cornerArea s p q A B) := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨u,v⟩ := z
    obtain ⟨h0,h1,h2,h3⟩ := hK (u,v) hz
    exact mem_corner hA hB hX hY hx hy h0 h1 h2 h3
  · have hs' : (s*p)*(-s*q)=-(p*q) := by linear_combination -(p*q)*hs
    have hh : (s*p)*(-s*q)<1 := by rw [hs']; linarith only [mul_nonneg hp hq]
    rw [volume_corner hA hB hX hY hx hy hh]
    congr 1
    unfold cornerArea
    have hd : 0<1+p*q := by positivity
    field_simp [hd.ne']
    have xx : (1+p*q)*X = A-s*p*B := by
      linear_combination -(p*q*X)*hs + hx - (s*p)*hy
    have yy : (1+p*q)*Y = B+s*q*A := by
      linear_combination -(p*q*Y)*hs + hy + (s*q)*hx
    linear_combination B*xx + A*yy

#print axioms corner_realizes_area
end OSP.Kuperberg

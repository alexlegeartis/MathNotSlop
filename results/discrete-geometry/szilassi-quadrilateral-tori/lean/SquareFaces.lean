import SquarePatch

open Finset Set Function Topology
noncomputable section
namespace Szilassi

theorem splitFaces_first {n:ℕ} (bits:Fin n→Bool) (i:Fin n) :
    splitFaces bits (firstTri i)=splitFace i (bits i) false := by
  unfold splitFaces firstTri
  simp

theorem splitFaces_second {n:ℕ} (bits:Fin n→Bool) (i:Fin n) :
    splitFaces bits (secondTri i)=splitFace i (bits i) true := by
  unfold splitFaces secondTri
  have E:(⟨(2*i.val+1)/2,by omega⟩:Fin n)=i:=Fin.ext (by change (2*i.val+1)/2=i.val; omega)
  simp [E]

-- Thus the term "quadrilateral face" includes a checked disk
-- homeomorphism, not just planarity of four labeled points.
theorem quad_face_is_square {n:ℕ} {P:Fin n→Row} {bits:Fin n→Bool}
    (h:EmbeddedQuadTorus n P bits) (i:Fin n) :
    Nonempty (UnitSquare ≃ₜ quadImage P bits i) := by
  have H (k l:Fin 4) (hn:k≠l) : corners i k≠corners i l :=
    fun he=>hn (h.corners_distinct i he)
  cases hb:bits i
  · have hD : FourDistinct (corners i 0) (corners i 1) (corners i 2) (corners i 3) :=
      ⟨H 0 1 (by decide),H 0 2 (by decide),H 0 3 (by decide),
        H 1 2 (by decide),H 1 3 (by decide),H 2 3 (by decide)⟩
    have E1:vertices (splitFaces bits (firstTri i))={corners i 0,corners i 1,corners i 2} := by
      rw [splitFaces_first,hb]; rfl
    have E2:vertices (splitFaces bits (secondTri i))={corners i 0,corners i 2,corners i 3} := by
      rw [splitFaces_second,hb]; rfl
    have hd := square_patch_homeomorphism _ _ _ _ P hD (splitFaces bits)
      ⟨firstTri i,E1⟩ ⟨secondTri i,E2⟩ h.embedding.injective
    have Ep:patch (corners i 0) (corners i 1) (corners i 2) (corners i 3) P=quadImage P bits i := by
      rw [quadImage_pair,E1,E2]; rfl
    rwa [Ep] at hd
  · have hD : FourDistinct (corners i 1) (corners i 2) (corners i 3) (corners i 0) :=
      ⟨H 1 2 (by decide),H 1 3 (by decide),H 1 0 (by decide),
        H 2 3 (by decide),H 2 0 (by decide),H 3 0 (by decide)⟩
    have E1:vertices (splitFaces bits (firstTri i))={corners i 1,corners i 2,corners i 3} := by
      rw [splitFaces_first,hb]; rfl
    have E2:vertices (splitFaces bits (secondTri i))={corners i 1,corners i 3,corners i 0} := by
      rw [splitFaces_second,hb]; rfl
    have hd := square_patch_homeomorphism _ _ _ _ P hD (splitFaces bits)
      ⟨firstTri i,E1⟩ ⟨secondTri i,E2⟩ h.embedding.injective
    have Ep:patch (corners i 1) (corners i 2) (corners i 3) (corners i 0) P=quadImage P bits i := by
      rw [quadImage_pair,E1,E2]; rfl
    rwa [Ep] at hd

end Szilassi

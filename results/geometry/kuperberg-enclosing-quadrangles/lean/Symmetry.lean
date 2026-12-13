import NormalizedSupport
import Strips
namespace OSP.Kuperberg
open MeasureTheory Set KuperbergQuadrilateral

def flipX : XY →ₗ[ℝ] XY := mkLin2 (-1,0) (0,1)
def flipAxes : XY →ₗ[ℝ] XY := mkLin2 (0,1) (1,0)

@[simp] theorem flipX_apply (p : XY) : flipX p=(-p.1,p.2) := by
  ext <;> simp [flipX,mkLin2_apply]
@[simp] theorem flipAxes_apply (p : XY) : flipAxes p=(p.2,p.1) := by
  ext <;> simp [flipAxes,mkLin2_apply]

theorem volume_flipX (K : Set XY) : volume (flipX '' K)=volume K := by
  unfold flipX
  rw [volume_image_mkLin2]
  norm_num [det2]
theorem volume_flipAxes (K : Set XY) : volume (flipAxes '' K)=volume K := by
  unfold flipAxes
  rw [volume_image_mkLin2]
  norm_num [det2]

theorem strip_flipX (K : Set XY) :
    strip (flipX '' K) Prod.fst = flipX '' strip K (fun p => -p.1) := by
  ext p
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,hp⟩
    exact ⟨q,⟨hq,by simpa using hp⟩,rfl⟩
  · rintro ⟨q,⟨hq,hp⟩,rfl⟩
    exact ⟨⟨q,hq,rfl⟩,by simpa using hp⟩
theorem strip_flipAxes (K : Set XY) :
    strip (flipAxes '' K) Prod.fst = flipAxes '' strip K Prod.snd := by
  ext p
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,hp⟩
    exact ⟨q,⟨hq,by simpa using hp⟩,rfl⟩
  · rintro ⟨q,⟨hq,hp⟩,rfl⟩
    exact ⟨⟨q,hq,rfl⟩,by simpa using hp⟩

theorem normalized_left_support {K : Set XY} {l r b t T X Y s : ℝ}
    (hcv : Convex ℝ K) (hl : 1 < l) (hr : 1 ≤ r)
    (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hTₗ : -1 ≤ T) (hTᵤ : T ≤ 1) (hX : -l ≤ X)
    (hYₗ : -b ≤ Y) (hYᵤ : Y ≤ t)
    (hA : ((-1,-1):XY) ∈ K) (hB : ((-1,1):XY) ∈ K)
    (hTip : ((-l,T):XY) ∈ K) (hp : ((X,Y):XY) ∈ K)
    (hfinite : volume (strip K fun p => -p.1) ≠ ⊤)
    (hbase : l-1 ≤ (volume (strip K fun p => -p.1)).toReal)
    (hs : |s| * max ((T+b)/(b+t)) (1-(T+b)/(b+t)) ≤ (l-1)/(l+r)) :
    1-(X+l)/(l+r) + s*((Y+b)/(b+t)) ≤
      1 + s*((T+b)/(b+t)) + 2*((volume (strip K fun p => -p.1)).toReal-(l-1))/(l+r) := by
  let K' := flipX '' K
  have hc : Convex ℝ K' := hcv.linear_image flipX
  have hf : volume (strip K' Prod.fst)=volume (strip K fun p => -p.1) := by dsimp [K']; rw [strip_flipX,volume_flipX]
  have mem {u v : ℝ} (h : ((u,v):XY)∈K) : ((-u,v):XY)∈K' := ⟨(u,v),h,by simp⟩
  have hn := normalized_right_support (K:=K') (l:=r) (r:=l) (X:= -X) (T:=T) (s:=s)
    hc hl hr hb ht hTₗ hTᵤ (by linarith) hYₗ hYᵤ
    (by simpa using mem hA) (by simpa using mem hB) (by simpa using mem hTip) (mem hp)
    (by change volume (strip K' Prod.fst)≠⊤; rwa [hf])
    (by change l-1≤(volume (strip K' Prod.fst)).toReal; rwa [hf])
    (by simpa [add_comm l r] using hs)
  change (-X+r)/(r+l)+_ ≤ 1+s*((T+b)/(b+t))+2*((volume (strip K' Prod.fst)).toReal-(l-1))/(r+l) at hn
  rw [hf,add_comm r l] at hn
  have hs' : (-X+r)/(l+r)=1-(X+l)/(l+r) := by
    field_simp [show l+r≠0 by linarith] <;> ring
  rwa [hs'] at hn

#print axioms normalized_left_support
end OSP.Kuperberg

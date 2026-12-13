import Symmetry

namespace OSP.Kuperberg
open MeasureTheory Set

theorem normalized_top_support {K : Set XY} {l r b t T X Y s : ℝ}
    (hcv : Convex ℝ K) (ht : 1 < t) (hb : 1 ≤ b)
    (hl : 1 ≤ l) (hr : 1 ≤ r)
    (hTₗ : -1 ≤ T) (hTᵤ : T ≤ 1) (hY : Y ≤ t)
    (hXₗ : -l ≤ X) (hXᵤ : X ≤ r)
    (hA : ((-1,1):XY) ∈ K) (hB : ((1,1):XY) ∈ K)
    (hTip : ((T,t):XY) ∈ K) (hp : ((X,Y):XY) ∈ K)
    (hfinite : volume (strip K Prod.snd) ≠ ⊤)
    (hbase : t-1 ≤ (volume (strip K Prod.snd)).toReal)
    (hs : |s| * max ((T+l)/(l+r)) (1-(T+l)/(l+r)) ≤ (t-1)/(b+t)) :
    (Y+b)/(b+t)+s*((X+l)/(l+r)) ≤
      1+s*((T+l)/(l+r))+2*((volume (strip K Prod.snd)).toReal-(t-1))/(b+t) := by
  let K' := flipAxes '' K
  have hc : Convex ℝ K' := hcv.linear_image flipAxes
  have hf : volume (strip K' Prod.fst)=volume (strip K Prod.snd) := by
    dsimp [K']; rw [strip_flipAxes,volume_flipAxes]
  have mem {u v : ℝ} (h : ((u,v):XY)∈K) : ((v,u):XY)∈K' := ⟨(u,v),h,by simp⟩
  have hn := normalized_right_support (K:=K') hc ht hb hl hr hTₗ hTᵤ hY hXₗ hXᵤ
    (mem hA) (mem hB) (mem hTip) (mem hp)
    (by change volume (strip K' Prod.fst)≠⊤; rwa [hf])
    (by change t-1≤(volume (strip K' Prod.fst)).toReal; rwa [hf]) hs
  change _ ≤ 1+s*((T+l)/(l+r))+2*((volume (strip K' Prod.fst)).toReal-(t-1))/(b+t) at hn
  rwa [hf] at hn

theorem strip_flipAxes_neg (K : Set XY) :
    strip (flipAxes '' K) (fun p => -p.1) = flipAxes '' strip K (fun p => -p.2) := by
  ext p
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,hp⟩
    exact ⟨q,⟨hq,by simpa using hp⟩,rfl⟩
  · rintro ⟨q,⟨hq,hp⟩,rfl⟩
    exact ⟨⟨q,hq,rfl⟩,by simpa using hp⟩

theorem normalized_bottom_support {K : Set XY} {l r b t T X Y s : ℝ}
    (hcv : Convex ℝ K) (hb : 1 < b) (ht : 1 ≤ t)
    (hl : 1 ≤ l) (hr : 1 ≤ r)
    (hTₗ : -1 ≤ T) (hTᵤ : T ≤ 1) (hY : -b ≤ Y)
    (hXₗ : -l ≤ X) (hXᵤ : X ≤ r)
    (hA : ((-1,-1):XY) ∈ K) (hB : ((1,-1):XY) ∈ K)
    (hTip : ((T,-b):XY) ∈ K) (hp : ((X,Y):XY) ∈ K)
    (hfinite : volume (strip K fun p => -p.2) ≠ ⊤)
    (hbase : b-1 ≤ (volume (strip K fun p => -p.2)).toReal)
    (hs : |s| * max ((T+l)/(l+r)) (1-(T+l)/(l+r)) ≤ (b-1)/(b+t)) :
    1-(Y+b)/(b+t)+s*((X+l)/(l+r)) ≤
      1+s*((T+l)/(l+r))+2*((volume (strip K fun p => -p.2)).toReal-(b-1))/(b+t) := by
  let K' := flipAxes '' K
  have hc : Convex ℝ K' := hcv.linear_image flipAxes
  have hf : volume (strip K' (fun p => -p.1))=volume (strip K fun p => -p.2) := by
    dsimp [K']; rw [strip_flipAxes_neg,volume_flipAxes]
  have mem {u v : ℝ} (h : ((u,v):XY)∈K) : ((v,u):XY)∈K' := ⟨(u,v),h,by simp⟩
  have hn := normalized_left_support (K:=K') hc hb ht hl hr hTₗ hTᵤ hY hXₗ hXᵤ
    (mem hA) (mem hB) (mem hTip) (mem hp)
    (by rwa [hf]) (by rwa [hf]) hs
  rwa [hf] at hn

#print axioms normalized_top_support
#print axioms normalized_bottom_support
end OSP.Kuperberg

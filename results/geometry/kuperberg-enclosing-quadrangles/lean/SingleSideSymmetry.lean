import OneSideAction
import VolumeQuad
namespace OSP.Kuperberg
open MeasureTheory Set KuperbergQuadrilateral

def unitFlip : XY →ᵃ[ℝ] XY :=
  (mkLin2 (-1,0) (0,1)).toAffineMap + AffineMap.const ℝ XY (1,0)
def unitSwap : XY →ᵃ[ℝ] XY := (mkLin2 (0,1) (1,0)).toAffineMap
def unitAnti : XY →ᵃ[ℝ] XY :=
  (mkLin2 (0,-1) (-1,0)).toAffineMap + AffineMap.const ℝ XY (1,1)
@[simp] theorem unitFlip_apply (p : XY) : unitFlip p=(1-p.1,p.2) := by
  ext <;> simp [unitFlip,mkLin2_apply] <;> ring
@[simp] theorem unitSwap_apply (p : XY) : unitSwap p=(p.2,p.1) := by
  ext <;> simp [unitSwap,mkLin2_apply]
@[simp] theorem unitAnti_apply (p : XY) : unitAnti p=(1-p.2,1-p.1) := by
  ext <;> simp [unitAnti,mkLin2_apply] <;> ring
theorem volume_unitFlip (Q : Set XY) : volume (unitFlip '' Q)=volume Q := by
  have E : unitFlip '' Q = (fun p : XY => ((1,0):XY)+mkLin2 (-1,0) (0,1) p) '' Q := by
    congr 1; funext p; ext <;> simp [mkLin2_apply] <;> ring
  rw [E,volume_image_affine]; norm_num [det2]
theorem volume_unitSwap (Q : Set XY) : volume (unitSwap '' Q)=volume Q := by
  change volume (mkLin2 (0,1) (1,0) '' Q)=volume Q
  rw [volume_image_mkLin2]; norm_num [det2]
theorem volume_unitAnti (Q : Set XY) : volume (unitAnti '' Q)=volume Q := by
  have E : unitAnti '' Q = (fun p : XY => ((1,1):XY)+mkLin2 (0,-1) (-1,0) p) '' Q := by
    congr 1; funext p; ext <;> simp [mkLin2_apply] <;> ring
  rw [E,volume_image_affine]; norm_num [det2]

def HasQuadVolume (K : Set XY) (A : ℝ) : Prop :=
  ∃ x y z w : XY, K⊆convexHull ℝ ({x,y,z,w}:Set XY) ∧
    volume (convexHull ℝ ({x,y,z,w}:Set XY))=ENNReal.ofReal A

theorem hasQuadVolume_pullback {K : Set XY} {A : ℝ} (f : XY →ᵃ[ℝ] XY)
    (hinv : ∀ p : XY, f (f p)=p) (hv : ∀ Q : Set XY, volume (f '' Q)=volume Q)
    (h : HasQuadVolume (f '' K) A) : HasQuadVolume K A := by
  obtain ⟨x,y,z,w,hm,ha⟩ := h
  have E : f '' convexHull ℝ ({x,y,z,w}:Set XY)=
      convexHull ℝ ({f x,f y,f z,f w}:Set XY) := by
    rw [AffineMap.image_convexHull]
    congr 1
    ext z'
    constructor
    · rintro ⟨q,hq,rfl⟩
      simp only [mem_insert_iff,mem_singleton_iff] at hq ⊢
      rcases hq with rfl|rfl|rfl|rfl <;> simp
    · intro hz
      simp only [mem_insert_iff,mem_singleton_iff] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact ⟨x,by simp,rfl⟩
      · exact ⟨y,by simp,rfl⟩
      · exact ⟨z,by simp,rfl⟩
      · exact ⟨w,by simp,rfl⟩
  refine ⟨f x,f y,f z,f w,?_,?_⟩
  · intro p hp
    rw [←E]
    exact ⟨f p,hm ⟨p,hp,rfl⟩,hinv p⟩
  · rw [←E,hv,ha]

def InUnitBox (K : Set XY) : Prop := ∀ p∈K, 0≤p.1 ∧ p.1≤1 ∧ 0≤p.2 ∧ p.2≤1
def RightSlope (K : Set XY) (d α a : ℝ) : Prop :=
  ∀ s : ℝ, |s| * max α (1-α)≤d → ∀ p∈K, p.1+s*p.2≤1+s*α+a
def LeftSlope (K : Set XY) (d α a : ℝ) : Prop :=
  ∀ s : ℝ, |s| * max α (1-α)≤d → ∀ p∈K, 1-p.1+s*p.2≤1+s*α+a
def TopSlope (K : Set XY) (d α a : ℝ) : Prop :=
  ∀ s : ℝ, |s| * max α (1-α)≤d → ∀ p∈K, p.2+s*p.1≤1+s*α+a
def BottomSlope (K : Set XY) (d α a : ℝ) : Prop :=
  ∀ s : ℝ, |s| * max α (1-α)≤d → ∀ p∈K, 1-p.2+s*p.1≤1+s*α+a

theorem right_side_branch {K : Set XY} {d α a : ℝ}
    (hd : 0≤d) (hd₁ : d<1) (ha : 0≤a) (hα₀ : 0≤α) (hα₁ : α≤1)
    (hb : InUnitBox K) (H : RightSlope K d α a) :
    HasQuadVolume K (1-singleGain d |α-1/2| + a) :=
  one_side_action hd hd₁ hα₀ hα₁ ha
    (fun p hp => ⟨(hb p hp).1,(hb p hp).2.2.1,(hb p hp).2.2.2⟩) H

theorem left_side_branch {K : Set XY} {d α a : ℝ}
    (hd : 0≤d) (hd₁ : d<1) (ha : 0≤a) (hα₀ : 0≤α) (hα₁ : α≤1)
    (hb : InUnitBox K) (H : LeftSlope K d α a) :
    HasQuadVolume K (1-singleGain d |α-1/2| + a) := by
  apply hasQuadVolume_pullback unitFlip (by intro p; ext <;> simp) volume_unitFlip
  apply right_side_branch hd hd₁ ha hα₀ hα₁
  · rintro p ⟨q,hq,rfl⟩
    obtain ⟨h0,h1,h2,h3⟩ := hb q hq
    simpa using And.intro (sub_nonneg.mpr h1) (And.intro (show 1-q.1≤1 by linarith) (And.intro h2 h3))
  · rintro s hs p ⟨q,hq,rfl⟩
    simpa using H s hs q hq

theorem top_side_branch {K : Set XY} {d α a : ℝ}
    (hd : 0≤d) (hd₁ : d<1) (ha : 0≤a) (hα₀ : 0≤α) (hα₁ : α≤1)
    (hb : InUnitBox K) (H : TopSlope K d α a) :
    HasQuadVolume K (1-singleGain d |α-1/2| + a) := by
  apply hasQuadVolume_pullback unitSwap (by intro p; ext <;> simp) volume_unitSwap
  apply right_side_branch hd hd₁ ha hα₀ hα₁
  · rintro p ⟨q,hq,rfl⟩
    obtain ⟨h0,h1,h2,h3⟩ := hb q hq
    simpa using And.intro h2 (And.intro h3 (And.intro h0 h1))
  · rintro s hs p ⟨q,hq,rfl⟩
    simpa using H s hs q hq

theorem bottom_side_branch {K : Set XY} {d α a : ℝ}
    (hd : 0≤d) (hd₁ : d<1) (ha : 0≤a) (hα₀ : 0≤α) (hα₁ : α≤1)
    (hb : InUnitBox K) (H : BottomSlope K d α a) :
    HasQuadVolume K (1-singleGain d |α-1/2| + a) := by
  apply hasQuadVolume_pullback unitAnti (by intro p; ext <;> simp) volume_unitAnti
  rw [show |α-1/2|=|(1-α)-1/2| by rw [show (1-α)-1/2=-(α-1/2) by ring,abs_neg]]
  apply right_side_branch hd hd₁ ha (sub_nonneg.mpr hα₁) (by linarith : 1-α≤1)
  · rintro p ⟨q,hq,rfl⟩
    obtain ⟨h0,h1,h2,h3⟩ := hb q hq
    simpa using And.intro (sub_nonneg.mpr h3) (And.intro (show 1-q.2≤1 by linarith)
      (And.intro (sub_nonneg.mpr h1) (show 1-q.1≤1 by linarith)))
  · rintro s hs p ⟨q,hq,rfl⟩
    have Hs : |-s| * max α (1-α) ≤ d := by
      have hm : max α (1-α)=max (1-α) (1-(1-α)) := by
        rw [show 1-(1-α)=α by ring, max_comm]
      rw [abs_neg,hm]
      exact hs
    have e := H (-s) Hs q hq
    rw [unitAnti_apply]
    dsimp only
    nlinarith only [e]
#print axioms bottom_side_branch
end OSP.Kuperberg

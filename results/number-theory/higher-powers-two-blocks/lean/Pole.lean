import Curve

noncomputable section
open Set Filter Topology
open scoped BigOperators Classical
namespace HB

theorem equal_pole_deg {f g : RF} (rf : RH f) (rg : RH g)
    (hdeg : dgr f=dgr g)
    (hp : poles f=poles g) (hunif : ∀ z∈poles f,∀ w∈poles f,
      localDeg f z=localDeg f w ∧ localDeg g z=localDeg g w) :
    ∀ z∈poles f,localDeg f z=localDeg g z := by
  intro z hz
  let S := fibersFin f rf none
  let T := fibersFin g rg none
  have he : S=T := by
    ext w
    change w∈fibersFin f rf none ↔ w∈fibersFin g rg none
    rw [mem_fiberFin rf,mem_fiberFin rg]
    exact Set.ext_iff.mp hp w
  have hzs : z∈S := (mem_fiberFin rf).mpr hz
  have hspos := Finset.card_pos.mpr ⟨z,hzs⟩
  have hs : ∑ w∈S,localDeg f w=S.card*localDeg f z := by
    calc
      _ = ∑ _w∈S,localDeg f z := by
        apply Finset.sum_congr rfl
        intro w hw
        exact (hunif z hz w ((mem_fiberFin rf).mp hw)).1.symm
      _ = _ := by simp
  have ht : ∑ w∈S,localDeg g w=S.card*localDeg g z := by
    calc
      _ = ∑ _w∈S,localDeg g z := by
        apply Finset.sum_congr rfl
        intro w hw
        exact (hunif z hz w ((mem_fiberFin rf).mp hw)).2.symm
      _ = _ := by simp
  have h1 : (∑ w∈S,localDeg f w)=dgr f := rf.fiberSum none
  have h2 : (∑ w∈T,localDeg g w)=dgr g := rg.fiberSum none
  rw [←he] at h2
  rw [hs] at h1
  rw [ht] at h2
  exact Nat.eq_of_mul_eq_mul_left hspos (h1.trans (hdeg.trans h2.symm))

theorem param_poles (wh : WeilHeight) (il : IntegralPoleLaw) (rh : RHtheorem)
    {k l : ℕ} (hk : 3≤k) (hl : 3≤l)
    {s : BadSeq k l} (p : ParamData s.U s.V) (hs : Saturation p.x p.y k l) :
    (poles p.x).Nonempty ∧ poles p.x=poles p.y ∧
    ∀ z∈poles p.x,localDeg p.x z=localDeg p.y z := by
  have hk' : 0<k := by omega
  have hl' : 0<l := by omega
  have hseq (i : ℕ) : regular p.x (p.t i) ∧ regular p.y (p.t i) ∧
      ∃ U V : ℕ,val p.x (p.t i)=U ∧ val p.y (p.t i)=V :=
    ⟨(param_regular hk' hl' p i).1,(param_regular hk' hl' p i).2,
     s.U (p.sel i),s.V (p.sel i),p.vx i,p.vy i⟩
  obtain ⟨hne,he,hu⟩ := il p.x p.y p.t p.prim hs.posX hs.posY
    p.finPole p.fewPole (param_height_large wh hk' hl' p) hseq
  exact ⟨hne,he,equal_pole_deg (rh _ hs.posX) (rh _ hs.posY) hs.equalDeg he hu⟩
end HB

import Param
import Degree

noncomputable section
open Set Filter Topology
namespace HB

theorem param_pre_finite {k l : ℕ} (rh : RHtheorem) {s : BadSeq k l} (p : ParamData s.U s.V) :
    (preMark p.x k).Finite ∧ (preMark p.y l).Finite := by
  constructor
  · rcases Nat.eq_zero_or_pos (dgr p.x) with h|h
    · rw [unmarked_constant h (s.good (p.sel 0)).1 (p.vx 0)]
      exact finite_empty
    · exact fin_mark (rh _ h) _
  · rcases Nat.eq_zero_or_pos (dgr p.y) with h|h
    · rw [unmarked_constant h (s.good (p.sel 0)).2.1 (p.vy 0)]
      exact finite_empty
    · exact fin_mark (rh _ h) _

theorem param_union_finite {k l : ℕ} (rh : RHtheorem) {s : BadSeq k l} (p : ParamData s.U s.V) :
    (unionMark p.x p.y k l).Finite := (param_pre_finite rh p).1.union (param_pre_finite rh p).2

theorem param_union_upper (wh : WeilHeight) (vc : VojtaCurve) (rh : RHtheorem)
    {k l : ℕ} (hk : 3≤k) (hl : 3≤l) {s : BadSeq k l} (p : ParamData s.U s.V) :
    ((unionMark p.x p.y k l).ncard:ℝ)-2 ≤ ((k:ℝ)*dgr p.x+(l:ℝ)*dgr p.y)/3 := by
  let A : ℝ := (k:ℝ)*dgr p.x+(l:ℝ)*dgr p.y
  let B : ℝ := ((unionMark p.x p.y k l).ncard:ℝ)-2
  have hk' : 0<k := by omega
  have hl' : 0<l := by omega
  have hA : 0<A := degree_weight_pos hk' hl' (param_deg_nonzero p)
  by_contra! h
  change A/3<B at h
  let η : ℝ := (B-A/3)/(2*(A+1))
  have hη : 0<η := div_pos (by linarith) (by linarith)
  have heq : η*(2*(A+1))=B-A/3 := by
    unfold η
    field_simp [show 2*(A+1)≠0 by linarith]
  have hgap : 0<B-η-(1/3+η)*A := by linarith
  obtain ⟨C,hC⟩ := vc p.x p.y k l (param_union_finite rh p) η hη
  obtain ⟨E,hE,hbound⟩ := bound_height wh hk' hl' p
  let g : ℝ := B-η-(1/3+η)*A
  have hg : 0<g := hgap
  have hlarge := (param_height_large wh hk' hl' p).eventually_ge_atTop ((C+(1/3+η)*E+1)/g)
  have hsmall := p.sub.eventually (s.small η hη)
  have hev : ∀ᶠ i : ℕ in atTop,False := by
    filter_upwards [hlarge,hsmall] with i hi hsi
    have hg' := s.good (p.sel i)
    have hreg := param_regular hk' hl' p i
    have hv := hC (p.t i) (s.U (p.sel i)) (s.V (p.sel i)) hk' hl' hg'.1 hg'.2.1
      hreg.1 hreg.2 (p.vx i) (p.vy i)
    change (B-η)*hRat (p.t i)-C≤_ at hv
    have hb := (abs_le.mp (hbound i)).2
    change L (P k l (s.U (p.sel i)) (s.V (p.sel i)))-A*hRat (p.t i)≤E at hb
    have hh := mul_le_mul_of_nonneg_left hb (by linarith : 0≤(1/3:ℝ)+η)
    have hbig := (div_le_iff₀ hg).mp hi
    change L (rad (P k l (s.U (p.sel i)) (s.V (p.sel i))))≤_ at hsi
    unfold g at hbig
    linarith
  exact hev.exists.elim (fun _ x => x)

structure Saturation (f g : RF) (k l : ℕ) : Prop where
  lenX : k=3
  lenY : l=3
  posX : 0<dgr f
  posY : 0<dgr g
  equalDeg : dgr f=dgr g
  markEq : preMark f 3=preMark g 3
  unramX : ∀ z∉preMark f 3,localDeg f z=1
  unramY : ∀ z∉preMark g 3,localDeg g z=1

theorem param_saturation (wh : WeilHeight) (vc : VojtaCurve) (rh : RHtheorem)
    {k l : ℕ} (hk : 3≤k) (hl : 3≤l) {s : BadSeq k l} (p : ParamData s.U s.V) :
    Saturation p.x p.y k l := by
  let D := unionMark p.x p.y k l
  let d := D.ncard
  have hfin : D.Finite := param_union_finite rh p
  have hmn := param_deg_nonzero p
  have hd : 2≤d := by
    rcases Nat.eq_zero_or_pos (dgr p.x) with h|h
    · have h' : 0<dgr p.y := by omega
      exact (by omega : 2≤(l-1)*dgr p.y+2).trans
        (mark_support_lb (rh _ h') h' l (by omega) hfin subset_union_right)
    · exact (by omega : 2≤(k-1)*dgr p.x+2).trans
        (mark_support_lb (rh _ h) h k (by omega) hfin subset_union_left)
  have hx : (k-1)*dgr p.x+2≤d := by
    rcases Nat.eq_zero_or_pos (dgr p.x) with h|h
    · simpa [h] using hd
    · exact mark_support_lb (rh _ h) h k (by omega) hfin subset_union_left
  have hy : (l-1)*dgr p.y+2≤d := by
    rcases Nat.eq_zero_or_pos (dgr p.y) with h|h
    · simpa [h] using hd
    · exact mark_support_lb (rh _ h) h l (by omega) hfin subset_union_right
  obtain ⟨rfl,rfl,hm,hmn',hd'⟩ := degree_equal hk hl hmn hd hx hy (param_union_upper wh vc rh hk hl p)
  have hn : 0<dgr p.y := hmn' ▸ hm
  have hfinX := (param_pre_finite rh p).1
  have hfinY := (param_pre_finite rh p).2
  have hcardX : (preMark p.x 3).ncard=d := by
    apply le_antisymm (ncard_le_ncard subset_union_left hfin)
    have h := mark_card_lb (rh _ hm) hm 3 (by decide)
    rw [←mark_ncard (rh _ hm) 3] at h
    change d≤_
    rw [hd']
    simpa using h
  have hcardY : (preMark p.y 3).ncard=d := by
    apply le_antisymm (ncard_le_ncard subset_union_right hfin)
    have h := mark_card_lb (rh _ hn) hn 3 (by decide)
    rw [←mark_ncard (rh _ hn) 3,←hmn'] at h
    change d≤_
    rw [hd']
    simpa using h
  have heX : preMark p.x 3=D := Set.eq_of_subset_of_ncard_le subset_union_left hcardX.ge hfin
  have heY : preMark p.y 3=D := Set.eq_of_subset_of_ncard_le subset_union_right hcardY.ge hfin
  exact ⟨rfl,rfl,hm,hn,hmn',heX.trans heY.symm,
    mark_saturates (rh _ hm) hm 3 (by decide) (by simpa [hd'] using hcardX),
    mark_saturates (rh _ hn) hn 3 (by decide) (by simpa [hd',hmn'] using hcardY)⟩
end HB

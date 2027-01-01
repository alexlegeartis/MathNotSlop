import Weights
open scoped BigOperators
namespace Borsuk8

noncomputable def F (a : Spec) : ℝ := energy a - 2*a 2
noncomputable def shift (a : Spec) : ℝ := (2/3-energy a)/2
noncomputable def shifted (a : Spec) : Spec := fun i => a i + 1/3 + shift a
noncomputable def scale (t : ℝ) (a : Spec) : Spec := fun i => t*a i
def Admissible (a : Spec) : Prop := Sorted a ∧ F a ≤ 4/3
def Boundary (a : Spec) : Prop := Sorted a ∧ F a = 4/3

theorem min_nonpos {a : Spec} (ha : Sorted a) : a 2 ≤ 0 := by
  linarith [ha.1,ha.2.1,ha.2.2]
theorem energy_nonneg (a : Spec) : 0 ≤ energy a := by
  unfold energy
  positivity
theorem energy_eq_zero {a : Spec} (h : energy a = 0) : a = 0 := by
  simp only [energy,Fin.sum_univ_three] at h
  have h0 : a 0 = 0 := by nlinarith [_root_.sq_nonneg (a 0),_root_.sq_nonneg (a 1),_root_.sq_nonneg (a 2)]
  have h1 : a 1 = 0 := by nlinarith [_root_.sq_nonneg (a 0),_root_.sq_nonneg (a 1),_root_.sq_nonneg (a 2)]
  have h2 : a 2 = 0 := by nlinarith [_root_.sq_nonneg (a 0),_root_.sq_nonneg (a 1),_root_.sq_nonneg (a 2)]
  funext i
  fin_cases i <;> assumption

theorem energy_min {a : Spec} (ha : Sorted a) : energy a ≤ 6*(a 2)^2 := by
  have h0 : 0 ≤ a 0-a 2 := by linarith [ha.1,ha.2.1]
  have h1 : 0 ≤ a 1-a 2 := by linarith [ha.2.1]
  have h := mul_nonneg h0 h1
  have he := ha.2.2
  simp only [energy,Fin.sum_univ_three]
  rw [show a 0 = -a 1-a 2 by linarith] at h ⊢
  nlinarith

theorem energy_upper {a : Spec} (ha : Admissible a) : energy a ≤ 2/3 := by
  have hm := min_nonpos ha.1
  have he := energy_min ha.1
  have hf := ha.2
  unfold F at hf
  by_contra! h
  have hmin : a 2 < -(1/3) := by
    by_contra! hmin
    have hh := mul_nonneg (show 0 ≤ a 2+1/3 by linarith) (show 0 ≤ 1/3-a 2 by linarith)
    nlinarith
  linarith

theorem shift_range {a : Spec} (ha : Admissible a) : 0 ≤ shift a ∧ shift a ≤ 1/3 := by
  unfold shift
  have he := energy_upper ha
  have hn := energy_nonneg a
  exact ⟨by linarith, by linarith⟩

theorem shifted_nonneg {a : Spec} (ha : Admissible a) (i : I) : 0 ≤ shifted a i := by
  have hf := ha.2
  unfold F at hf
  have h1 := ha.1.1
  have h2 := ha.1.2.1
  fin_cases i
  · change 0 ≤ a 0 + 1/3 + (2/3-energy a)/2
    linarith
  · change 0 ≤ a 1 + 1/3 + (2/3-energy a)/2
    linarith
  · change 0 ≤ a 2 + 1/3 + (2/3-energy a)/2
    linarith

theorem shifted_order {a : Spec} (ha : Sorted a) :
    shifted a 1 ≤ shifted a 0 ∧ shifted a 2 ≤ shifted a 1 := by
  unfold shifted
  exact ⟨by linarith [ha.1],by linarith [ha.2.1]⟩

theorem boundary_data {a : Spec} (h : Boundary a) :
    shifted a 2 = 0 ∧
    shifted a 0 + shifted a 1 = 1+3*shift a ∧
    shifted a 0 * shifted a 1 = 3*shift a*(1+shift a) ∧
    1/2 ≤ shifted a 0 ∧ 2*shift a ≤ shifted a 1 := by
  have hA : Admissible a := ⟨h.1,h.2.le⟩
  have hs := shift_range hA
  have he : energy a = 2/3-2*shift a := by unfold shift; ring
  have hm : shifted a 2 = 0 := by
    have hf := h.2
    unfold F at hf
    unfold shifted
    linarith
  have hsum : shifted a 0 + shifted a 1 = 1+3*shift a := by
    have htr := h.1.2.2
    unfold shifted at hm ⊢
    linarith
  have hsq : (shifted a 0)^2+(shifted a 1)^2 = energy a+3*(1/3+shift a)^2 := by
    have htr := h.1.2.2
    have hsum2 : ∑ i, (shifted a i)^2 = energy a+3*(1/3+shift a)^2 := by
      simp only [energy,shifted,Fin.sum_univ_three]
      linear_combination (2*(1/3+shift a))*htr
    simpa [Fin.sum_univ_three,hm] using hsum2
  have hprod : shifted a 0 * shifted a 1 = 3*shift a*(1+shift a) := by
    rw [he] at hsq
    nlinarith [congrArg (fun x : ℝ => x^2) hsum]
  have hord := (shifted_order h.1).1
  have hp : 1/2 ≤ shifted a 0 := by linarith [hs.1]
  have hq : 2*shift a ≤ shifted a 1 := by
    by_contra! hq
    have hp' : 0 < shifted a 0-2*shift a := by linarith [hs.2]
    have hn' := mul_neg_of_pos_of_neg hp' (show shifted a 1-2*shift a<0 by linarith)
    have hpoly : (shifted a 0-2*shift a)*(shifted a 1-2*shift a) =
        shift a+(shift a)^2 := by
      linear_combination hprod - 2*shift a*hsum
    rw [hpoly] at hn'
    nlinarith [hs.1,_root_.sq_nonneg (shift a)]
  exact ⟨hm,hsum,hprod,hp,hq⟩

theorem shift_zero_spec {a : Spec} (ha : Boundary a) (h0 : shift a = 0) :
    a 0 = 2/3 ∧ a 1 = -1/3 ∧ a 2 = -1/3 := by
  obtain ⟨hm,hsum,hprod,hp,hq⟩ := boundary_data ha
  rw [h0] at hprod hsum
  norm_num at hprod hsum
  have hq0 : shifted a 1 = 0 := hprod.resolve_left (by linarith)
  unfold shifted at hm hsum hq0
  exact ⟨by linarith,by linarith,by linarith⟩

theorem mass_shift {a b : Spec} (ha : Sorted a) (hb : Sorted b) {w : Wgt} (hw : DS w) :
    mass (shifted a) (shifted b) w = mass a b w + 3*(1/3+shift a)*(1/3+shift b) := by
  have e := ds_decomp hw a b
  have e' := ds_decomp hw (shifted a) (shifted b)
  have he : mass (shifted a) (shifted b) w - revMass (shifted a) (shifted b) =
      mass a b w - revMass a b := by
    rw [e,e']
    unfold shifted
    ring
  have hr : revMass (shifted a) (shifted b) =
      revMass a b + 3*(1/3+shift a)*(1/3+shift b) := by
    have h1 := ha.2.2
    have h2 := hb.2.2
    simp only [revMass,shifted]
    linear_combination (1/3+shift b)*h1+(1/3+shift a)*h2
  linarith

theorem shifted_dist {a b : Spec} (ha : Sorted a) (hb : Sorted b) {w : Wgt} (hw : DS w) :
    wDist a b w = 2+6*shift a*shift b-2*mass (shifted a) (shifted b) w := by
  rw [mass_shift ha hb hw]
  unfold shift wDist
  ring

theorem prefix2_mass {a b : Spec} (ha : Boundary a) (hb : Boundary b) {w : Wgt} (hw : DS w) :
    shifted a 1*shifted b 1 ≤ mass (shifted a) (shifted b) w := by
  have hA : Admissible a := ⟨ha.1,ha.2.le⟩
  have hB : Admissible b := ⟨hb.1,hb.2.le⟩
  have ha0 := shifted_nonneg hA 0
  have ha1 := shifted_nonneg hA 1
  have hb0 := shifted_nonneg hB 0
  have hb1 := shifted_nonneg hB 1
  have ga := (shifted_order ha.1).1
  have gb := (shifted_order hb.1).1
  have hza := (boundary_data ha).1
  have hzb := (boundary_data hb).1
  have h00 := hw.1 0 0
  have h01 := hw.1 0 1
  have h10 := hw.1 1 0
  have h11 := hw.1 1 1
  have h22 := hw.1 2 2
  have hrow0 := hw.2.1 0
  have hrow1 := hw.2.1 1
  have hcol2 := hw.2.2 2
  simp only [Fin.sum_univ_three] at hrow0 hrow1 hcol2
  have hprefix : w 0 0+w 0 1+w 1 0+w 1 1 = 1+w 2 2 := by linarith
  have hp0 : shifted a 1*shifted b 1 ≤ shifted a 0*shifted b 0 :=
    mul_le_mul ga gb hb1 ha0
  have hp1 : shifted a 1*shifted b 1 ≤ shifted a 0*shifted b 1 := mul_le_mul_of_nonneg_right ga hb1
  have hp2 : shifted a 1*shifted b 1 ≤ shifted a 1*shifted b 0 := mul_le_mul_of_nonneg_left gb ha1
  have h0 := mul_le_mul_of_nonneg_right hp0 h00
  have h1 := mul_le_mul_of_nonneg_right hp1 h01
  have h2 := mul_le_mul_of_nonneg_right hp2 h10
  have h3 := mul_nonneg (mul_nonneg ha1 hb1) h22
  simp only [mass,Fin.sum_univ_three,hza,hzb,mul_zero,zero_mul,add_zero]
  nlinarith [congrArg (fun t : ℝ => shifted a 1*shifted b 1*t) hprefix]

theorem top_mass {a b : Spec} (ha : Boundary a) (hb : Boundary b) {w : Wgt} (hw : DS w) :
    shifted a 0*shifted b 0*w 0 0 ≤ mass (shifted a) (shifted b) w := by
  have hA : Admissible a := ⟨ha.1,ha.2.le⟩
  have hB : Admissible b := ⟨hb.1,hb.2.le⟩
  have ha0 := shifted_nonneg hA 0
  have ha1 := shifted_nonneg hA 1
  have hb0 := shifted_nonneg hB 0
  have hb1 := shifted_nonneg hB 1
  have hza := (boundary_data ha).1
  have hzb := (boundary_data hb).1
  have h01 := hw.1 0 1
  have h10 := hw.1 1 0
  have h11 := hw.1 1 1
  simp only [mass,Fin.sum_univ_three,hza,hzb,mul_zero,zero_mul,add_zero]
  have n0 : 0 ≤ shifted a 0*shifted b 1*w 0 1 := by positivity
  have n1 : 0 ≤ shifted a 1*shifted b 0*w 1 0 := by positivity
  have n2 : 0 ≤ shifted a 1*shifted b 1*w 1 1 := by positivity
  linarith

theorem boundary_dist {a b : Spec} (ha : Boundary a) (hb : Boundary b) {w : Wgt} (hw : DS w) :
    wDist a b w ≤ 2-2*shift a*shift b := by
  have sa := (shift_range ⟨ha.1,ha.2.le⟩).1
  have sb := (shift_range ⟨hb.1,hb.2.le⟩).1
  have qa := (boundary_data ha).2.2.2.2
  have qb := (boundary_data hb).2.2.2.2
  have hq := mul_le_mul qa qb (by linarith) (by linarith)
  have hm := prefix2_mass ha hb hw
  rw [shifted_dist ha.1 hb.1 hw]
  nlinarith

theorem boundary_gap {a b : Spec} (ha : Boundary a) (hb : Boundary b) {w : Wgt} (hw : DS w)
    (hov : (1/400 : ℝ) ≤ w 0 0) : wDist a b w ≤ 2-1/3200 := by
  have pa := (boundary_data ha).2.2.2.1
  have pb := (boundary_data hb).2.2.2.1
  have h1 : (1/4 : ℝ) ≤ shifted a 0 * shifted b 0 := by
    have h := mul_le_mul pa pb (by norm_num : (0:ℝ)≤1/2) (by linarith)
    norm_num at h
    exact h
  have htop : (1/1600 : ℝ) ≤ mass (shifted a) (shifted b) w := by
    have h := mul_le_mul h1 hov (by norm_num : (0:ℝ)≤1/400) (by linarith)
    norm_num at h
    exact h.trans (top_mass ha hb hw)
  have h2 := boundary_dist ha hb hw
  have h3 := shifted_dist ha.1 hb.1 hw
  linarith

theorem sorted_scale {a : Spec} (ha : Sorted a) {t : ℝ} (ht : 0 ≤ t) : Sorted (scale t a) := by
  unfold Sorted scale
  refine ⟨mul_le_mul_of_nonneg_left ha.1 ht,mul_le_mul_of_nonneg_left ha.2.1 ht,?_⟩
  linear_combination t*ha.2.2

theorem energy_scale (t : ℝ) (a : Spec) : energy (scale t a) = t^2*energy a := by
  simp only [energy,scale,Fin.sum_univ_three]
  ring

theorem mass_scale (t r : ℝ) (a b : Spec) (w : Wgt) :
    mass (scale t a) (scale r b) w = t*r*mass a b w := by
  simp only [mass,scale,Fin.sum_univ_three]
  ring

theorem F_scale (t : ℝ) (a : Spec) : F (scale t a) = t^2*energy a-2*t*a 2 := by
  rw [F,energy_scale,scale]
  ring

theorem scale_bound (a b : Spec) (w : Wgt) {t r d : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (ha : energy a ≤ d) (hb : energy b ≤ d) (hd : wDist a b w ≤ d) (hn : 0 ≤ d) :
    wDist (scale t a) (scale r b) w ≤ d := by
  have hta : 0 ≤ t*(1-r) := mul_nonneg ht.1 (by linarith [hr.2])
  have hrb : 0 ≤ (1-t)*r := mul_nonneg (by linarith [ht.2]) hr.1
  have htr : 0 ≤ t*r := mul_nonneg ht.1 hr.1
  have ha' := mul_le_mul_of_nonneg_left ha hta
  have hb' := mul_le_mul_of_nonneg_left hb hrb
  have hd' := mul_le_mul_of_nonneg_left hd htr
  have h0 := mul_nonneg (mul_nonneg ht.1 (show 0≤1-t by linarith [ht.2])) (energy_nonneg a)
  have h1 := mul_nonneg (mul_nonneg hr.1 (show 0≤1-r by linarith [hr.2])) (energy_nonneg b)
  have h2 := mul_nonneg (mul_nonneg (show 0≤1-t by linarith [ht.2]) (show 0≤1-r by linarith [hr.2])) hn
  rw [wDist,energy_scale,energy_scale,mass_scale]
  unfold wDist at hd'
  nlinarith

theorem scale_strict (a b : Spec) (w : Wgt) {t r : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (ha : energy a ≤ 2/3) (hb : energy b ≤ 2/3) (hd : wDist a b w ≤ 2)
    (htr : t < 1 ∨ r < 1) :
    wDist (scale t a) (scale r b) w < 2 := by
  -- Same convex combination but all corner terms other than (1,1) are at most 2/3.
  have ht0 := ht.1
  have ht1 := ht.2
  have hr0 := hr.1
  have hr1 := hr.2
  have hta : 0 ≤ t*(1-r) := mul_nonneg ht0 (by linarith)
  have hrb : 0 ≤ (1-t)*r := mul_nonneg (by linarith) hr0
  have hprod : 0 ≤ t*r := mul_nonneg ht0 hr0
  have ha' := mul_le_mul_of_nonneg_left ha hta
  have hb' := mul_le_mul_of_nonneg_left hb hrb
  have hd' := mul_le_mul_of_nonneg_left hd hprod
  have h0 := mul_nonneg (mul_nonneg ht0 (show 0≤1-t by linarith)) (energy_nonneg a)
  have h1 := mul_nonneg (mul_nonneg hr0 (show 0≤1-r by linarith)) (energy_nonneg b)
  have h2 := mul_nonneg (show 0≤1-t by linarith) (show 0≤1-r by linarith)
  have htrlt : t*r < 1 := by
    rcases htr with h | h
    · exact lt_of_le_of_lt (by nlinarith [mul_nonneg ht0 (show 0≤1-r by linarith)] : t*r ≤ t) h
    · exact lt_of_le_of_lt (by nlinarith [mul_nonneg hr0 (show 0≤1-t by linarith)] : t*r ≤ r) h
  rw [wDist,energy_scale,energy_scale,mass_scale]
  unfold wDist at hd'
  nlinarith

end Borsuk8

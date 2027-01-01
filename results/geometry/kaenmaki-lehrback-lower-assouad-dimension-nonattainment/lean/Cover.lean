import Counts
import Geometry
import Mathlib.Data.Nat.Find

namespace LowerAssouad
open Set
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem depth_below {R : ℝ} (hR : 0<R) (hR1 : R≤1) :
    ∃ k : ℕ, scale k≤R ∧ R<5*scale k := by
  have Hex : ∃ k : ℕ, scale k≤R := by
    obtain ⟨k,hk⟩ := scale_small hR
    exact ⟨k,hk.le⟩
  let k := Nat.find Hex
  have hk : scale k≤R := Nat.find_spec Hex
  refine ⟨k,hk,?_⟩
  by_cases hk0 : k=0
  · rw [hk0,scale_zero]; linarith
  · have hprev : ¬scale (k-1)≤R := Nat.find_min Hex (by omega)
    have hsucc : k-1+1=k := by omega
    have he := scale_succ (k-1)
    rw [hsucc] at he
    linarith

theorem depth_above {R : ℝ} (hR : 0<R) (hR1 : R<1) :
    ∃ k : ℕ, R<scale k ∧ scale k≤5*R := by
  have Hex : ∃ k : ℕ, scale k≤R := by
    obtain ⟨k,hk⟩ := scale_small hR
    exact ⟨k,hk.le⟩
  let j := Nat.find Hex
  have hj : scale j≤R := Nat.find_spec Hex
  have hj0 : j≠0 := by intro he; rw [he,scale_zero] at hj; linarith
  have hprev : ¬scale (j-1)≤R := Nat.find_min Hex (by omega)
  have he := scale_succ (j-1)
  have he' : j-1+1=j := by omega
  rw [he'] at he
  exact ⟨j-1,lt_of_not_ge hprev,by linarith⟩

theorem scale_inverse (k : ℕ) : (5:ℝ)^k*scale k=1 := by
  unfold scale
  rw [← mul_pow]
  norm_num

theorem scale_ratio {k j : ℕ} (h : k≤j) :
    scale k/scale j=(5:ℝ)^(j-k) := by
  apply (div_eq_iff (scale_nonzero j)).mpr
  have he : scale j=scale k*scale (j-k) := by rw [←scale_add,Nat.add_sub_of_le h]
  rw [he,← mul_assoc,mul_comm ((5:ℝ)^(j-k)) (scale k),mul_assoc,scale_inverse,mul_one]

def covers (x : F) (R r : ℝ) (centers : Finset F) : Prop :=
  ∀ y : F, dist y x≤R → ∃ z∈centers, dist y z≤r

def lowerExp (t : ℝ) : Prop :=
  0≤t ∧ ∃ c>0, ∀ (x : F) (r R : ℝ), 0<r → r<R → R<Metric.diam F →
    ∀ centers : Finset F, covers x R r centers → c*(R/r)^t≤(centers.card:ℝ)

def upperExp (t : ℝ) : Prop :=
  0≤t ∧ ∃ C>0, ∀ (x : F) (r R : ℝ), 0<r → r<R → R<Metric.diam F →
    ∃ centers : Finset F, covers x R r centers ∧ (centers.card:ℝ)≤C*(R/r)^t

def sDim : ℝ := Real.log 3/Real.log 5

theorem sDim_pos : 0<sDim := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem five_pow_s : (5:ℝ)^sDim=3 := by
  rw [Real.rpow_def_of_pos (by norm_num),sDim]
  have h : Real.log (5:ℝ)≠0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [show Real.log (5:ℝ)*(Real.log 3/Real.log 5)=Real.log 3 by field_simp]
  exact Real.exp_log (by norm_num)

theorem pow_rpow_swap (k : ℕ) (t : ℝ) :
    ((5:ℝ)^k)^t=((5:ℝ)^t)^k := by
  rw [← Real.rpow_natCast_mul (by norm_num),← Real.rpow_mul_natCast (by norm_num),mul_comm]

def descPoint (v : Word) (hv : valid root v) (L : ℕ)
    (w : ↥(desc (walk root v) L)) : F :=
  ⟨lo (v++w.val),lo_mem_F ((valid_append root v w.val).mpr ⟨hv,(mem_desc.mp w.property).2⟩)⟩

theorem descPoint_mem (v : Word) (hv : valid root v) (L : ℕ)
    (w : ↥(desc (walk root v) L)) : descPoint v hv L w ∈ cyl (v++w.val) :=
  interval_lo _

theorem descPoint_sep (v : Word) (hv : valid root v) (L : ℕ)
    {w z : ↥(desc (walk root v) L)} (hne : w≠z) :
    scale (v.length+L)≤dist (descPoint v hv L w) (descPoint v hv L z) := by
  have hw := (mem_desc.mp w.property).1
  have hz := (mem_desc.mp z.property).1
  have hne' : v++w.val≠v++z.val := by
    intro h
    apply hne
    apply Subtype.ext
    simpa using h
  have H := cyl_sep (by simp [hw,hz] : (v++w.val).length=(v++z.val).length) hne'
    (descPoint_mem v hv L w) (descPoint_mem v hv L z)
  simpa [hw] using H

theorem descendant_cover_lower {x : F} {R r : ℝ} {v : Word} (hv : valid root v)
    (hxv : x∈cyl v) (hR : scale v.length≤R) (L : ℕ)
    (hr : 2*r<scale (v.length+L)) (centers : Finset F) (hc : covers x R r centers) :
    N (walk root v) L≤centers.card := by
  classical
  let D := desc (walk root v) L
  have H (w : ↥D) : ∃ z∈centers, dist (descPoint v hv L w) z≤r := by
    apply hc
    exact (cyl_diam (cyl_nested v w.val (descPoint_mem v hv L w)) hxv).trans hR
  choose z hz hd using H
  let f : ↥D → ↥centers := fun w => ⟨z w,hz w⟩
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hn
    have Hsep := descPoint_sep v hv L hn
    have he : z a=z b := congrArg Subtype.val hab
    have htriangle := dist_triangle (descPoint v hv L a) (z a) (descPoint v hv L b)
    have hda := hd a
    have hdb := hd b
    rw [he,dist_comm (z b) _] at htriangle
    rw [he] at hda
    linarith
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [D,N] using hcard

theorem descendant_cover_upper {x : F} {R r : ℝ} {v : Word} (hv : valid root v)
    (hxv : x∈cyl v) (hR : R<scale v.length) (L : ℕ)
    (hr : scale (v.length+L)≤r) :
    ∃ centers : Finset F, covers x R r centers ∧ centers.card≤N (walk root v) L := by
  classical
  let D := desc (walk root v) L
  let centers := D.attach.image (descPoint v hv L)
  refine ⟨centers,?_,?_⟩
  · intro y hy
    have hyv : y∈cyl v := by
      by_contra hn
      have H := cyl_sep_outside hxv hn
      rw [dist_comm] at H
      linarith
    rw [cyl_partition hv L] at hyv
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hyv
    obtain ⟨hm,hyw⟩ := Set.mem_iUnion.mp hw
    let u : ↥D := ⟨w,hm⟩
    refine ⟨descPoint v hv L u,Finset.mem_image.mpr ⟨u,by simp,rfl⟩,?_⟩
    have H := cyl_diam hyw (descPoint_mem v hv L u)
    have hlen := (mem_desc.mp hm).1
    exact H.trans (by simpa [hlen] using hr)
  · exact (Finset.card_image_le.trans_eq Finset.card_attach)

theorem all_lower (t : ℝ) (ht : 0≤t) (hts : t<sDim) : lowerExp t := by
  let rate : ℝ := (5:ℝ)^t
  have rate1 : 1≤rate := Real.one_le_rpow (by norm_num) ht
  have rate3 : rate<3 := by
    unfold rate
    rw [← five_pow_s]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hts
  obtain ⟨c,hc,H⟩ := uniform_count rate1 rate3
  let c' := min (c/(50:ℝ)^t) (1/(50:ℝ)^t)
  have hc' : 0<c' := lt_min (by positivity) (by positivity)
  refine ⟨ht,c',hc',?_⟩
  intro x r R hr hrr hR centers hcover
  have hR1 : R<1 := hR.trans_le F_diam_upper
  have hR0 : 0<R := hr.trans hrr
  by_cases hfar : 50*r<R
  · obtain ⟨k,hk,hk2⟩ := depth_below hR0 hR1.le
    obtain ⟨j,hj,hj2⟩ := depth_above (show 0<2*r by positivity) (by linarith)
    have hjk : k≤j := by
      by_contra hn
      have hscale := scale_mono (by omega : j≤k)
      linarith
    obtain ⟨v,hv,hxv⟩ := F_level x.property k
    have hvl := (mem_desc.mp hv).1
    have hvalid := (mem_desc.mp hv).2
    let L := j-k
    have hlen : v.length+L=j := by rw [hvl]; exact Nat.add_sub_of_le hjk
    have hN := descendant_cover_lower hvalid hxv (by simpa [hvl] using hk) L
      (by simpa [hlen] using hj) centers hcover
    have hN' : (N (walk root v) L : ℝ)≤centers.card := by exact_mod_cast hN
    have hlegal := legal_walk root (by trivial) v
    have hlow := H (walk root v) hlegal L
    have hratio : R/r≤50*((5:ℝ)^L) := by
      have he := scale_ratio hjk
      change scale k/scale j=(5:ℝ)^L at he
      rw [← he]
      apply (div_le_iff₀ hr).mpr
      have H1 : scale j≤10*r := by linarith
      have H2 : 5*scale k≤50*(scale k/scale j)*r := by
        rw [show 50*(scale k/scale j)*r=(50*scale k*r)/scale j by ring]
        apply (le_div_iff₀ (scale_pos j)).mpr
        have hp := mul_le_mul_of_nonneg_left H1 (scale_pos k).le
        nlinarith
      exact (le_of_lt hk2).trans H2
    have hpow := Real.rpow_le_rpow (by positivity : 0≤R/r) hratio ht
    rw [Real.mul_rpow (by norm_num) (by positivity),pow_rpow_swap] at hpow
    have hpow' : (R/r)^t≤(50:ℝ)^t*rate^L := hpow
    calc
      _ ≤ (c/(50:ℝ)^t)*(R/r)^t :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (c/(50:ℝ)^t)*((50:ℝ)^t*rate^L) :=
        mul_le_mul_of_nonneg_left hpow' (by positivity)
      _ = c*rate^L := by field_simp
      _ ≤ _ := hlow.trans hN'
  · have hratio : R/r≤50 := (div_le_iff₀ hr).mpr (by linarith)
    have Hpow := Real.rpow_le_rpow (by positivity : 0≤R/r) hratio ht
    have hc1 : (1:ℝ)≤centers.card := by
      obtain ⟨z,hz,_⟩ := hcover x (by simpa using hR0.le)
      exact_mod_cast (Finset.card_pos.mpr ⟨z,hz⟩)
    calc
      _ ≤ (1/(50:ℝ)^t)*(R/r)^t :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (1/(50:ℝ)^t)*(50:ℝ)^t := mul_le_mul_of_nonneg_left Hpow (by positivity)
      _ = 1 := by field_simp
      _ ≤ _ := hc1

theorem upper_s : upperExp sDim := by
  refine ⟨sDim_pos.le,(25:ℝ)^sDim,by positivity,?_⟩
  intro x r R hr hrr hR
  have hR1 : R<1 := hR.trans_le F_diam_upper
  have hR0 : 0<R := hr.trans hrr
  obtain ⟨k,hk,hk2⟩ := depth_above hR0 hR1
  obtain ⟨j,hj,hj2⟩ := depth_below hr (hrr.trans hR1).le
  have hjk : k≤j := by
    by_contra hn
    have H := scale_mono (by omega : j≤k)
    linarith
  obtain ⟨v,hv,hxv⟩ := F_level x.property k
  have hvl := (mem_desc.mp hv).1
  have hvalid := (mem_desc.mp hv).2
  let L := j-k
  have hlen : v.length+L=j := by rw [hvl]; exact Nat.add_sub_of_le hjk
  obtain ⟨centers,hcov,hN⟩ := descendant_cover_upper hvalid hxv (by simpa [hvl] using hk) L
    (by simpa [hlen] using hj)
  refine ⟨centers,hcov,?_⟩
  have hN' : (centers.card:ℝ)≤(3:ℝ)^L := by exact_mod_cast hN.trans (N_upper _ _)
  have hratio : (5:ℝ)^L≤25*(R/r) := by
    have he := scale_ratio hjk
    change scale k/scale j=(5:ℝ)^L at he
    rw [←he]
    apply (div_le_iff₀ (scale_pos j)).mpr
    have hp : r≤5*scale j := hj2.le
    have h1 : 5*R≤25*(R/r)*scale j := by
      have hq : R/r≥0 := by positivity
      have hrq : R/r*r=R := by field_simp
      nlinarith
    linarith
  have Hpow := Real.rpow_le_rpow (by positivity : 0≤(5:ℝ)^L) hratio sDim_pos.le
  rw [Real.mul_rpow (by norm_num) (by positivity),pow_rpow_swap,five_pow_s] at Hpow
  exact hN'.trans Hpow

#print axioms all_lower
#print axioms upper_s
end
end LowerAssouad

import HardyNorm
open scoped ENNReal
open Filter Set MeasureTheory
namespace Jackson
noncomputable section

theorem weighted_mem (p : ℝ≥0∞) {W f : ℝ → ℝ} (hW : MemLp W p volume)
    (hH : MemLp (wn W (fun x => f x-f 0)) p volume) :
    MemLp (wn W f) p volume := by
  convert hH.add (hW.const_smul (f 0)) using 1
  ext x
  simp [wn,smul_eq_mul]
  ring

theorem constant_tail_bound {p : ℝ≥0∞} (hp : 1≤p) {W f : ℝ → ℝ} {C R : ℝ}
    (hW : MemLp W p volume) (hH : MemLp (wn W (fun x => f x-f 0)) p volume)
    (hb : pw p W (fun x => f x-f 0)≤C) (ht : ptail p W f R≤C) :
    |f 0| * pn p (volume.restrict (ptailset R)) W ≤ 2*C := by
  have hf := weighted_mem p hW hH
  let μ := volume.restrict (ptailset R)
  have he : (fun x => f 0*W x) = wn W f + (-(wn W (fun x => f x-f 0))) := by
    ext x; simp [wn]; ring
  have ha := pn_add hp (hf.restrict (ptailset R)) ((hH.restrict (ptailset R)).neg)
  change pn p μ _ ≤ pn p μ _ + pn p μ _ at ha
  rw [← he,pn_scale] at ha
  have hneg : pn p μ (-(wn W (fun x => f x-f 0))) =
      pn p μ (wn W (fun x => f x-f 0)) := by
    rw [show -(wn W (fun x => f x-f 0)) = (fun x => (-1:ℝ)*wn W (fun x => f x-f 0) x) by ext; simp,pn_scale]
    simp
  rw [hneg] at ha
  have hh := pn_restrict hH (ptailset R)
  change pn p μ _ ≤ pw p W _ at hh
  change pn p μ (wn W f) ≤ C at ht
  linarith

theorem weighted_bound {p : ℝ≥0∞} (hp : 1≤p) {W f : ℝ → ℝ} {C R : ℝ}
    (hW : MemLp W p volume) (hpos : ∀x,0<W x)
    (hH : MemLp (wn W (fun x => f x-f 0)) p volume)
    (hb : pw p W (fun x => f x-f 0)≤C) (ht : ptail p W f R≤C) :
    pw p W f ≤ C+(2*C/(pn p (volume.restrict (ptailset R)) W))*pn p volume W := by
  have hh := constant_tail_bound hp hW hH hb ht
  have hden := tail_positive hp hpos hW R
  have hc : |f 0|≤2*C/(pn p (volume.restrict (ptailset R)) W) := (le_div_iff₀ hden).mpr hh
  have he : wn W f = wn W (fun x => f x-f 0)+(fun x => f 0*W x) := by
    ext x; simp [wn]; ring
  unfold pw
  rw [he]
  have hM : MemLp (fun x => f 0*W x) p volume := hW.const_smul (f 0)
  calc
    pn p volume _ ≤ pn p volume (wn W (fun x => f x-f 0))+pn p volume (fun x => f 0*W x) :=
      pn_add hp hH hM
    _ ≤ _ := by
      rw [pn_scale]
      exact add_le_add hb (mul_le_mul_of_nonneg_right hc (pn_nonneg ..))

theorem cutoff_tail {p : ℝ≥0∞} {W f : ℝ → ℝ} (hf : MemLp (wn W f) p volume)
    (hcont : Continuous W) (hfc : Continuous f) (R : ℝ) :
    MemLp (wn W (fun x => (1-cut R x)*f x)) p volume ∧
    pw p W (fun x => (1-cut R x)*f x) ≤ ptail p W f R := by
  let g := (ptailset R).indicator (wn W f)
  have hg : MemLp g p volume := hf.indicator (tail_measurable R)
  have hcont' : Continuous (wn W (fun x => (1-cut R x)*f x)) :=
    ((continuous_const.sub (cut_cont R)).mul hfc).mul hcont
  have hb : ∀ x, |wn W (fun x => (1-cut R x)*f x) x|≤|g x| := by
    intro x
    have hc := cut_bounds R x
    by_cases h : x ∈ ptailset R
    · simp [g, Set.indicator_of_mem h, wn,abs_mul,abs_of_nonneg (sub_nonneg.mpr hc.2)]
      nlinarith [abs_nonneg (f x),abs_nonneg (W x),mul_nonneg (sub_nonneg.mpr hc.2) (abs_nonneg (f x)),
        mul_nonneg hc.1 (mul_nonneg (abs_nonneg (f x)) (abs_nonneg (W x)))]
    · have h' : |x|≤R := le_of_lt (lt_of_not_ge h)
      simp [g,Set.indicator_of_notMem h,wn,cut_one h']
  have hm := hg.of_le hcont'.aestronglyMeasurable (by
    filter_upwards [] with x
    simpa [Real.norm_eq_abs] using hb x)
  refine ⟨hm,?_⟩
  have hpn := pn_mono hg hb
  unfold pw ptail
  have he : pn p volume g = pn p (volume.restrict (ptailset R)) (wn W f) := by
    unfold pn g
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (tail_measurable R)]
  rwa [he] at hpn

theorem cutoff_mem {p : ℝ≥0∞} {W f : ℝ → ℝ} (hW : Continuous W)
    (hf : Continuous f) (hm : MemLp (wn W f) p volume) (R : ℝ) :
    MemLp (wn W (fun x => cut R x*f x)) p volume := by
  have hc : Continuous (wn W (fun x => cut R x*f x)) := ((cut_cont R).mul hf).mul hW
  apply hm.of_le hc.aestronglyMeasurable
  filter_upwards [] with x
  have h := cut_bounds R x
  simp [wn, Real.norm_eq_abs,abs_mul,abs_of_nonneg h.1]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) h.2) (abs_nonneg _)

theorem weighted_triangle3 {p : ℝ≥0∞} (hp : 1≤p) {a b c W : ℝ → ℝ}
    (ha : MemLp (wn W a) p volume) (hb : MemLp (wn W b) p volume)
    (hc : MemLp (wn W c) p volume) :
    MemLp (wn W (fun x => a x+b x+c x)) p volume ∧
    pw p W (fun x => a x+b x+c x)≤pw p W a+pw p W b+pw p W c := by
  have he : wn W (fun x => a x+b x+c x) = wn W a+wn W b+wn W c := by
    ext x; simp [wn]; ring
  refine ⟨by rw [he]; exact (ha.add hb).add hc,?_⟩
  unfold pw
  rw [he]
  exact le_trans (pn_add hp (ha.add hb) hc) (add_le_add_left (pn_add hp ha hb) _)

end
end Jackson

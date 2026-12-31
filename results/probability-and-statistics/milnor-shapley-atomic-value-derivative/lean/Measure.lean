import Cuts
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Data.Finset.Max

namespace MS
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

/-- The right-continuous Stieltjes representative and its actual measure. -/
def cdf (P : Param) : StieltjesFunction ℝ := (w_profile P).mono.stieltjesFunction
def μ (P : Param) : Measure ℝ := (cdf P).measure

theorem cdf_eq (P : Param) (x : ℝ) : cdf P x=Function.rightLim (w P) x := rfl
theorem cdf_mono (P : Param) : Monotone (cdf P) := (cdf P).mono
theorem cdf_bounds (P : Param) (x : ℝ) : 0≤cdf P x ∧ cdf P x≤1 := by
  rw [cdf_eq]
  exact ⟨((w_profile P).nonneg x).trans ((w_profile P).mono.le_rightLim le_rfl),
    ((w_profile P).mono.rightLim_le (by show x<x+1; linarith)).trans ((w_profile P).le_one (x+1))⟩

theorem cdf_low (P : Param) {x : ℝ} (hx : x<0) : cdf P x=0 := by
  apply le_antisymm _ (cdf_bounds P x).1
  rw [cdf_eq,← (w_profile P).low 0 le_rfl]
  exact (w_profile P).mono.rightLim_le hx

theorem cdf_high (P : Param) {x : ℝ} (hx : P.R≤x) : cdf P x=1 := by
  apply le_antisymm (cdf_bounds P x).2
  rw [← (w_profile P).high x hx,cdf_eq]
  exact (w_profile P).mono.le_rightLim le_rfl

theorem cdf_bot (P : Param) : Tendsto (cdf P) atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
  exact (cdf_low P hx).symm

theorem cdf_top (P : Param) : Tendsto (cdf P) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop P.R] with x hx
  exact (cdf_high P hx).symm

theorem μ_probability (P : Param) : IsProbabilityMeasure (μ P) :=
  (cdf P).isProbabilityMeasure (cdf_bot P) (cdf_top P)
instance (P : Param) : IsProbabilityMeasure (μ P) := μ_probability P

theorem cdf_left_zero (P : Param) : Function.leftLim (cdf P) 0=0 := by
  rw [(cdf_mono P).leftLim_eq_sSup]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨cdf P (-1),⟨-1,by norm_num,rfl⟩⟩
    · rintro a ⟨x,hx,rfl⟩
      rw [cdf_low P hx]
  · have hb : BddAbove (cdf P '' Iio 0) :=
      ⟨1,by rintro _ ⟨x,hx,rfl⟩; exact (cdf_bounds P x).2⟩
    have hm : cdf P (-1)∈cdf P '' Iio 0 := ⟨-1,by norm_num,rfl⟩
    rw [cdf_low P (by norm_num : (-1:ℝ)<0)] at hm
    exact le_csSup hb hm

theorem μ_Icc (P : Param) : μ P (Icc 0 P.R)=1 := by
  unfold μ
  rw [StieltjesFunction.measure_Icc,cdf_high P le_rfl,cdf_left_zero,sub_zero,ENNReal.ofReal_one]

theorem μ_outside (P : Param) : μ P (Icc 0 P.R)ᶜ=0 := by
  rw [measure_compl measurableSet_Icc (by finiteness), μ_Icc,measure_univ]
  simp

/-- Oscillation on the actual open interval bounds its Stieltjes mass,
including when either endpoint carries an atom. -/
theorem μ_interval_le (P : Param) {u v δ : ℝ} (hδ : 0≤δ)
    (hosc : ∀ x∈Ioo u v, ∀ y∈Ioo u v, w P y-w P x≤δ) :
    μ P (Ioo u v) ≤ ENNReal.ofReal δ := by
  by_cases huv : u<v
  · unfold μ
    rw [StieltjesFunction.measure_Ioo]
    apply ENNReal.ofReal_le_ofReal
    have hh : Function.leftLim (cdf P) v≤cdf P u+δ := by
      rw [(cdf_mono P).leftLim_eq_sSup]
      apply csSup_le
      · exact ⟨cdf P (v-1),⟨v-1,show v-1<v by linarith,rfl⟩⟩
      · rintro a ⟨z,hz,rfl⟩
        change z<v at hz
        by_cases hzu : z≤u
        · exact ((cdf_mono P) hzu).trans (by linarith)
        · let y := (z+v)/2
          have hy : y∈Ioo u v := ⟨show u<y by dsimp [y]; linarith [lt_of_not_ge hzu],show y<v by dsimp [y]; linarith⟩
          have hz' : z<y := by dsimp [y]; linarith [hz]
          have hzd : cdf P z≤w P y := by rw [cdf_eq]; exact (w_profile P).mono.rightLim_le hz'
          have hwy : w P y-δ≤cdf P u := by
            rw [cdf_eq,(w_profile P).mono.rightLim_eq_sInf]
            apply le_csInf
            · exact ⟨w P (u+1),⟨u+1,show u<u+1 by linarith,rfl⟩⟩
            · rintro b ⟨x,hx,rfl⟩
              change u<x at hx
              by_cases hxv : x<v
              · have h := hosc x ⟨hx,hxv⟩ y hy
                linarith
              · let m := (u+v)/2
                have hm : m∈Ioo u v := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
                have hm' := hosc m hm y hy
                have hw := (w_profile P).mono (show m≤x by dsimp [m]; linarith [le_of_not_gt hxv])
                linarith
          linarith
    linarith
  · rw [Ioo_eq_empty huv,measure_empty]
    exact bot_le

/-- Associate to each cut c the next larger cut, or c itself if none exists.
This supplies a finite interval cover, indexed by actual cuts, avoiding
sorting (the largest-left-cut observation was supplied by collaborator III). -/
def nextCut (E : Finset ℝ) (c : ℝ) : ℝ :=
  if h : (E.filter (fun z=>c<z)).Nonempty then (E.filter (fun z=>c<z)).min' h else c
def cutGap (E : Finset ℝ) (c : ℝ) : Set ℝ := Ioo c (nextCut E c)

theorem gap_no_cut (E : Finset ℝ) (c : ℝ) {x y : ℝ}
    (hx : x∈cutGap E c) (hy : y∈cutGap E c) :
    ∀ z∈E, z∉Icc x y := by
  intro z hz hmem
  have hc : c<z := hx.1.trans_le hmem.1
  have hd : z<nextCut E c := hmem.2.trans_lt hy.2
  have hm : z∈E.filter (fun z=>c<z) := Finset.mem_filter.mpr ⟨hz,hc⟩
  have H : (E.filter (fun z=>c<z)).Nonempty := ⟨z,hm⟩
  rw [nextCut,dif_pos H] at hd
  exact not_lt_of_ge (Finset.min'_le _ z hm) hd

theorem gap_cover {E : Finset ℝ} {a b : ℝ} (ha : a∈E) (hb : b∈E) :
    ((↑E : Set ℝ)ᶜ ∩ Icc a b) ⊆ ⋃ c : ↥E, cutGap E c.val := by
  classical
  intro x hx
  have hnot : x∉E := hx.1
  have hax : a<x := lt_of_le_of_ne hx.2.1 (fun e => hnot (e ▸ ha))
  have hxb : x<b := lt_of_le_of_ne hx.2.2 (fun e => hnot (e.symm ▸ hb))
  let L := E.filter (fun z=>z<x)
  have hL : L.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hax⟩⟩
  let c := L.max' hL
  have hc := Finset.mem_filter.mp (L.max'_mem hL)
  have hc' : c<x := hc.2
  let V := E.filter (fun z=>c<z)
  have hV : V.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hb,hc'.trans hxb⟩⟩
  let d := V.min' hV
  have hd := Finset.mem_filter.mp (V.min'_mem hV)
  have hxd : x<d := by
    by_contra hn
    have hdx : d≤x := le_of_not_gt hn
    have hdx' : d<x := lt_of_le_of_ne hdx (fun e => hnot (e ▸ hd.1))
    have hle : d≤c := L.le_max' d (Finset.mem_filter.mpr ⟨hd.1,hdx'⟩)
    exact (not_lt_of_ge hle) hd.2
  refine mem_iUnion.mpr ⟨⟨c,hc.1⟩,hc',?_⟩
  change x<nextCut E c
  rw [nextCut,dif_pos hV]
  exact hxd

/-- The desired measure bound on the complement of the finite cut set,
using at most |E| bounded gaps plus the zero-mass exterior. -/
theorem cut_measure_le (P : Param) (m n : ℕ)
    (herr : ∀ x, 0≤w P x-v P n x ∧ w P x-v P n x≤(1/2:ℝ)^(n/m)) :
    μ P (↑(cuts P n) : Set ℝ)ᶜ ≤
      ENNReal.ofReal (2*((2*(n+3).choose 3+1:ℕ):ℝ)*(1/2:ℝ)^(n/m)) := by
  classical
  let E := cuts P n
  let δ : ℝ := 2*(1/2:ℝ)^(n/m)
  have hδ : 0≤δ := by positivity
  have hosc : ∀ c : ↥E, ∀ x∈cutGap E c.val, ∀ y∈cutGap E c.val,
      w P y-w P x≤δ := by
    intro c x hx y hy
    have he : v P n x=v P n y := by
      rcases le_total x y with hxy|hyx
      · exact finite_constant P n hxy (gap_no_cut E c.val hx hy)
      · exact (finite_constant P n hyx (gap_no_cut E c.val hy hx)).symm
    have h1 := (herr x).1
    have h2 := (herr y).2
    dsimp [δ]
    linarith
  have hg : ∀ c : ↥E, μ P (cutGap E c.val)≤ENNReal.ofReal δ :=
    fun c => μ_interval_le P hδ (hosc c)
  have hc : (↑E : Set ℝ)ᶜ ∩ Icc 0 P.R ⊆ ⋃ c : ↥E, cutGap E c.val :=
    gap_cover (zero_cut P n) (R_cut P n)
  have he : (↑E : Set ℝ)ᶜ ⊆ (⋃ c : ↥E, cutGap E c.val) ∪ (Icc 0 P.R)ᶜ := by
    intro x hx
    by_cases h : x∈Icc 0 P.R
    · exact Or.inl (hc ⟨hx,h⟩)
    · exact Or.inr h
  calc
    _ ≤ μ P ((⋃ c : ↥E,cutGap E c.val) ∪ (Icc 0 P.R)ᶜ) := measure_mono he
    _ ≤ μ P (⋃ c : ↥E,cutGap E c.val) + μ P (Icc 0 P.R)ᶜ := measure_union_le _ _
    _ = _ := by rw [μ_outside,add_zero]
    _ ≤ ∑' c : ↥E, μ P (cutGap E c.val) := measure_iUnion_le _
    _ ≤ ∑' _c : ↥E, ENNReal.ofReal δ := ENNReal.tsum_le_tsum hg
    _ = (E.card:ℝ≥0∞)*ENNReal.ofReal δ := by simp [tsum_fintype,nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (2*((2*(n+3).choose 3+1:ℕ):ℝ)*(1/2:ℝ)^(n/m)) := by
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hcard : (E.card:ℝ)≤((2*(n+3).choose 3+1:ℕ):ℝ) := by
        exact_mod_cast (show E.card≤2*(n+3).choose 3+1 from (cuts_card P n).trans (Nat.le_succ _))
      dsimp [δ]
      nlinarith [mul_le_mul_of_nonneg_right hcard (show 0≤(1/2:ℝ)^(n/m) by positivity)]

end
end MS

import Difference
import Peel
open MeasureTheory Set Filter
noncomputable section
namespace Maxima

def IdAt (m r : ℕ) (f : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ z, 0 < z → z ≤ A → down m f r z = cube (m+r) f z

theorem near_box {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {p A e : ℝ} (hf0 : f 0 = p) (hg0 : g 0 = p) (hA : 0 < A) (he : 0 < e)
    (ord : ∀ t ∈ Icc (0:ℝ) A, g t ≤ f t) :
    ∃ B, 0 < B ∧ B ≤ A ∧ ∀ t ∈ Icc (0:ℝ) B,
      p-e ≤ g t ∧ g t ≤ f t ∧ f t ≤ p+e := by
  obtain ⟨bf,hbf,bf'⟩ := Metric.continuousAt_iff.mp hf.continuousAt e he
  obtain ⟨bg,hbg,bg'⟩ := Metric.continuousAt_iff.mp hg.continuousAt e he
  let B := min A (min bf bg / 2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hBA : B ≤ A := min_le_left _ _
  refine ⟨B,hB,hBA,?_⟩
  intro t ht
  have hfb : B < bf := calc
    B ≤ min bf bg / 2 := min_le_right _ _
    _ ≤ bf / 2 := by gcongr; exact min_le_left _ _
    _ < bf := by linarith
  have hgb : B < bg := calc
    B ≤ min bf bg / 2 := min_le_right _ _
    _ ≤ bg / 2 := by gcongr; exact min_le_right _ _
    _ < bg := by linarith
  have h1 := bf' (show dist t 0 < bf by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hfb)
  have h2 := bg' (show dist t 0 < bg by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hgb)
  rw [Real.dist_eq,hf0,abs_lt] at h1
  rw [Real.dist_eq,hg0,abs_lt] at h2
  exact ⟨by linarith, ord t ⟨ht.1,ht.2.trans hBA⟩,by linarith⟩

theorem gap_choice {p b J q : ℝ} (hp : 0 < p) (hb : 0 < b)
    (hJ : q < J) (N : ℕ) :
    ∃ e, 0 < e ∧ e < p ∧ e < b ∧
      (p+e)^N*(b+e)*q < (p-e)^N*(b-e)*J := by
  let D := fun e => (p-e)^N*(b-e)*J-(p+e)^N*(b+e)*q
  have hc : Continuous D := by dsimp [D]; fun_prop
  have hp0 : 0 < D 0 := by
    dsimp [D]
    simp only [sub_zero,add_zero]
    nlinarith [mul_lt_mul_of_pos_left hJ (by positivity : 0 < p^N*b)]
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp (show ContinuousAt D 0 from hc.continuousAt) (D 0) hp0
  let e := min (min δ p) b / 2
  have he : 0 < e := by dsimp [e]; positivity
  have hm : 0 < min (min δ p) b := by positivity
  have hlt : e < min (min δ p) b := by dsimp [e]; linarith
  have hδ' := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hp' := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hb' := hlt.trans_le (min_le_right _ _)
  have hh' := hh (show dist e 0 < δ by rw [Real.dist_eq,sub_zero,abs_of_pos he]; exact hδ')
  rw [Real.dist_eq,abs_lt] at hh'
  exact ⟨e,he,hp',hb',by dsimp [D] at hh'; linarith⟩

theorem positive_lead {f g : ℝ → ℝ} {A b : ℝ} (hA : 0 < A)
    (ord : ∀ t ∈ Icc (0:ℝ) A, g t ≤ f t) {k : ℕ} (hb : b ≠ 0)
    (small : SmallAt (fun t => f t-g t-b*t^k) k) : 0 < b := by
  by_contra! h
  have hn : b < 0 := lt_of_le_of_ne h hb
  obtain ⟨δ,hδ,h⟩ := small (-b/2) (by linarith)
  let t := min A δ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hm : 0 < min A δ := by positivity
  have hmin : t < min A δ := by dsimp [t]; linarith
  have hbound := h t ht (hmin.trans_le (min_le_right _ _))
  have ho := ord t ⟨ht.le,(hmin.trans_le (min_le_left _ _)).le⟩
  rw [abs_le] at hbound
  nlinarith [mul_neg_of_neg_of_pos hn (pow_pos ht k)]

theorem no_lead {m : ℕ} (hm : 1 ≤ m) (r : ℕ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    {p A : ℝ} (hp : 0 < p) (hf0 : f 0=p) (hg0 : g 0=p) (hA : 0 < A)
    (ord : ∀ t ∈ Icc (0:ℝ) A, g t ≤ f t)
    (eqf : IdAt m (r+1) f A) (eqg : IdAt m (r+1) g A)
    {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (hb : b ≠ 0)
    (small : SmallAt (fun t => f t-g t-b*t^k) k) : False := by
  let d := m+r+1
  have hd : 0 < d := by omega
  have hbp := positive_lead hA ord hb small
  have hg' := moment_strict hm hk r
  obtain ⟨e,he,hep,heb,hgap⟩ := gap_choice hp hbp hg' (d-1)
  obtain ⟨B,hB,hBA,hbox⟩ := near_box hf hg hf0 hg0 hA he ord
  obtain ⟨δ,hδ,hsmall⟩ := small e he
  let T := min B (δ/2)
  have hT : 0 < T := by dsimp [T]; positivity
  have hTB : T ≤ B := min_le_left _ _
  have hTd : T < δ := (min_le_right B (δ/2)).trans_lt (by linarith)
  have htbox (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) := hbox t ⟨ht.1,ht.2.trans hTB⟩
  have hpoly (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
      (b-e)*t^k ≤ f t-g t ∧ f t-g t ≤ (b+e)*t^k := by
    by_cases h0 : t=0
    · subst t
      simp [hf0,hg0,zero_pow (show k≠0 by omega)]
    have hs := hsmall t (lt_of_le_of_ne ht.1 (Ne.symm h0)) (ht.2.trans_lt hTd)
    rw [abs_le] at hs
    constructor <;> nlinarith [hs.1,hs.2]
  let z := T/(d:ℝ)
  have hz : 0 < z := by dsimp [z]; positivity
  have hbz : (d:ℝ)*z = T := by dsimp [z]; field_simp
  have hdz : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hzT : z ≤ T := by nlinarith
  have hzA : z ≤ A := hzT.trans (hTB.trans hBA)
  have hdif := down_diff hm hf hg (sub_nonneg.mpr hep.le) htbox (r+1) hz.le
      (show ((m+(r+1):ℕ):ℝ)*z ≤ T by exact hbz.le)
  have hcube := cube_diff hf hg (show 1 ≤ d by omega) (sub_nonneg.mpr hep.le)
      htbox hz.le hzT
  have hsum := sum_mono hm (show Continuous (fun t : ℝ => (b-e)*t^k) by fun_prop)
      (hf.sub hg) (fun t ht => (hpoly t ht).1) (r+1) hz.le
      (show ((m+(r+1):ℕ):ℝ)*z ≤ T by exact hbz.le)
  rw [sum_pow hm k (r+1) (b-e) z] at hsum
  have havg : avg (fun v => f (z*v)-g (z*v)) ≤ avg (fun v => (b+e)*(z*v)^k) := by
    apply avg_mono
    · exact (hf.sub hg).comp (continuous_const.mul continuous_id)
    · fun_prop
    intro v hv
    exact (hpoly _ ⟨mul_nonneg hz.le hv.1,(mul_le_of_le_one_right hz.le hv.2).trans hzT⟩).2
  have havge : avg (fun v => (b+e)*(z*v)^k) = (b+e)*z^k/(k+1:ℝ) := by
    simp_rw [mul_pow,← mul_assoc (b+e)]
    rw [avg_mul,avg_pow]
    ring
  rw [havge] at havg
  have h1 := mul_le_mul_of_nonneg_left hsum (pow_nonneg (sub_nonneg.mpr hep.le) (d-1))
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg d))
      (pow_nonneg (by positivity : 0 ≤ p+e) (d-1))
  change (p-e)^(d-1)*sumCoord m (fun t=>f t-g t) (r+1) z ≤
      down m f (r+1) z-down m g (r+1) z ∧ _ at hdif
  have heq : down m f (r+1) z-down m g (r+1) z =
      cube d f z-cube d g z := by rw [eqf z hz hzA,eqg z hz hzA]; rfl
  have hc := (((h1.trans hdif.1).trans_eq heq).trans hcube.2).trans h2
  change (p+e)^(d-1)*(b+e)*((d:ℝ)/(k+1:ℝ)) < (p-e)^(d-1)*(b-e)*moment m k (r+1) at hgap
  apply (not_lt_of_ge hc)
  convert mul_lt_mul_of_pos_right hgap (pow_pos hz k) using 1 <;> ring

end Maxima

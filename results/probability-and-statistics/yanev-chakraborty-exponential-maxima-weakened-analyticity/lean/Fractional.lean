import Examples
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Maxima

def frac (K : ℕ) (x : ℝ) : ℝ := x ^ ((K:ℝ)+1/2)

theorem frac_zero (K : ℕ) : frac K 0=0 := by
  unfold frac
  exact Real.zero_rpow (by positivity)

theorem frac_smooth (K : ℕ) : ContDiff ℝ K (frac K) := by
  unfold frac
  exact contDiff_id.rpow_const_of_le (by linarith)

theorem frac_deriv_zero {K : ℕ} (hK : 1≤K) :
    HasDerivAt (frac K) 0 0 := by
  have hK' : (1:ℝ)≤K := by exact_mod_cast hK
  have he : 1 < (K:ℝ)+1/2 := by linarith
  have h := Real.hasDerivAt_rpow_const (x:=0) (p:=(K:ℝ)+1/2) (Or.inr he.le)
  unfold frac
  simpa only [Real.zero_rpow (by linarith : (K:ℝ)+1/2-1≠0),mul_zero] using h

theorem frac_pos (K : ℕ) {x : ℝ} (hx : 0<x) : 0<frac K x :=
  Real.rpow_pos_of_pos hx _

theorem frac_sq (K : ℕ) {x : ℝ} (hx : 0<x) :
    (frac K x)^2 = x^(2*K+1) := by
  unfold frac
  rw [pow_two,← Real.rpow_add hx,show (K:ℝ)+1/2+((K:ℝ)+1/2)=((2*K+1:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]

theorem frac_small {K j : ℕ} (hj : j≤K) : SmallAt (frac K) j := by
  intro ε he
  let a := (K:ℝ)+1/2-(j:ℝ)
  have hc : (j:ℝ)≤K := by exact_mod_cast hj
  have ha : 0<a := by dsimp [a]; linarith
  have Hc : ContinuousAt (fun x : ℝ => x^a) 0 :=
    continuousAt_id.rpow_const (Or.inr ha.le)
  have hz : (0:ℝ)^a=0 := Real.zero_rpow ha.ne'
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp Hc ε he
  refine ⟨δ,hδ,?_⟩
  intro x hx hxd
  have hdist := hh (show dist x 0 < δ by rw [Real.dist_eq,sub_zero,abs_of_pos hx]; exact hxd)
  rw [Real.dist_eq,hz,sub_zero,abs_of_nonneg (Real.rpow_nonneg hx.le _)] at hdist
  have heq : frac K x=x^j*x^a := by
    unfold frac
    rw [← Real.rpow_natCast,← Real.rpow_add hx]
    congr 1; dsimp [a]; ring
  rw [abs_of_pos (frac_pos K hx),heq]
  exact (mul_le_mul_of_nonneg_left hdist.le (pow_nonneg hx.le _)).trans_eq (mul_comm _ _)

theorem leading_unique {h : ℝ→ℝ} {j : ℕ} (small1 : SmallAt h j) {b : ℝ}
    (small2 : SmallAt (fun x=>h x-b*x^j) j) : b=0 := by
  by_contra hb
  let e := |b|/4
  have he : 0<e := by exact div_pos (abs_pos.mpr hb) (by norm_num)
  obtain ⟨δ,hδ,h1⟩ := small1 e he
  obtain ⟨s,hs,h2⟩ := small2 e he
  let x := min δ s / 2
  have hx : 0<x := by dsimp [x]; positivity
  have hm : 0<min δ s := by positivity
  have hxl : x<min δ s := by dsimp [x]; linarith
  have hp := h1 x hx (hxl.trans_le (min_le_left _ _))
  have hq := h2 x hx (hxl.trans_le (min_le_right _ _))
  change |h x-b*x^j| ≤ e*x^j at hq
  have H : |b*x^j|≤2*e*x^j := calc
    _ = |h x-(h x-b*x^j)| := by congr 1; ring
    _ ≤ |h x|+|h x-b*x^j| := abs_sub _ _
    _ ≤ _ := by linarith
  rw [abs_mul,abs_of_nonneg (pow_nonneg hx.le _)] at H
  have H' : |b|≤2*e := (mul_le_mul_iff_left₀ (pow_pos hx j)).mp H
  dsimp [e] at H'
  linarith [abs_pos.mpr hb]

theorem frac_not_next {K : ℕ} (hK : 1≤K) {A : ℝ} (hA : 0<A) :
    ¬ContDiffOn ℝ (K+1:ℕ) (frac K) (Icc 0 A) := by
  intro hf
  let a := coeff (frac K) (Icc 0 A)
  have tay := taylor_all hA hf
  have h0 : a 0=0 := by simp [a,coeff,frac_zero]
  have h1 : a 1=0 := by
    have hh := (frac_deriv_zero hK).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc hA).uniqueDiffWithinAt (show (0:ℝ)∈Icc 0 A from ⟨le_rfl,hA.le⟩))
    simp [a,coeff,hh]
  have hv := coeff_vanish h0 h1 (fun j hj => tay j (hj.trans (by omega)))
    (fun j _ hj b hb ht => hb (leading_unique (frac_small hj) ht))
  have hx (x : ℝ) : ∑ i∈Finset.range (K+1),a i*x^i=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hv i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),zero_mul]
  let b := a (K+1)
  have small : SmallAt (fun x=>frac K x-b*x^(K+1)) (K+1) := by
    simpa only [Finset.sum_range_succ,← show a=coeff (frac K) (Icc 0 A) from rfl, hx,zero_add,b] using tay (K+1) le_rfl
  obtain ⟨δ,hδ,hh⟩ := small 1 zero_lt_one
  let M := |b|+1
  have hM : 0<M := by dsimp [M]; linarith [abs_nonneg b]
  let z := min δ (1/M^2) / 2
  have hz : 0<z := by dsimp [z]; positivity
  have hmin : 0<min δ (1/M^2) := by positivity
  have huz : z<min δ (1/M^2) := by dsimp [z]; linarith
  have h := hh z hz (huz.trans_le (min_le_left _ _))
  change |frac K z-b*z^(K+1)| ≤ 1*z^(K+1) at h
  have hb : frac K z ≤ M*z^(K+1) := by
    have hb' : b ≤ |b| := le_abs_self b
    rw [abs_le] at h
    dsimp [M]
    nlinarith [mul_le_mul_of_nonneg_right hb' (pow_nonneg hz.le (K+1))]
  have hs := pow_le_pow_left₀ (frac_pos K hz).le hb 2
  rw [frac_sq K hz,mul_pow,← pow_mul] at hs
  have e : (K+1)*2=(2*K+1)+1 := by omega
  rw [e,pow_succ z (2*K+1)] at hs
  have hs' : z^(2*K+1)*1 ≤ z^(2*K+1)*(M^2*z) := by
    calc
      _ = z^(2*K+1) := mul_one _
      _ ≤ _ := hs
      _ = _ := by ring
  have hs'' := (mul_le_mul_iff_right₀ (pow_pos hz (2*K+1))).mp hs'
  have hb' : z<1/M^2 := huz.trans_le (min_le_right _ _)
  have hbad := (lt_div_iff₀ (pow_pos hM _)).mp hb'
  nlinarith

theorem frac_no_right_analytic {K : ℕ} (hK : 1≤K) : NoRightAnalytic (frac K) := by
  intro g B hB hg he
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  let A := min B (δ/2)
  have hA : 0<A := by dsimp [A]; positivity
  have hdf : ContDiffOn ℝ (K+1:ℕ) g (Icc 0 A) := by
    intro t ht
    have htδ : t<δ := (ht.2.trans (min_le_right B (δ/2))).trans_lt (by linarith)
    have hball : t∈Metric.ball (0:ℝ) δ := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; exact htδ
    exact (hh hball).contDiffAt.contDiffWithinAt
  exact frac_not_next hK hA (hdf.congr (fun t ht=>he t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩))

theorem fractional_witness {K : ℕ} (hK : 1≤K) :
    Pdf (unitDensity (frac K)) ∧ 0<unitDensity (frac K) 0 ∧
    ContDiffOn ℝ K (unitDensity (frac K)) (Icc 0 1) ∧
    OneSign (unitDensity (frac K))
      (expo (unitDensity (frac K) 0) (slope (unitDensity (frac K)) 1)) 1 ∧
    NoRightAnalytic (unitDensity (frac K)) := by
  have hc := (frac_smooth K).continuous
  have hn : ∀ t∈Icc (0:ℝ) 1,0≤frac K t := fun t ht => Real.rpow_nonneg ht.1 _
  exact ⟨unit_pdf hc hn,by rw [unit_value (frac_zero K)]; exact normConst_pos hc hn,
    unit_smooth (frac_smooth K),unit_sign hc (frac_zero K) (frac_deriv_zero hK) hn,
    unit_nonanalytic hc hn (frac_no_right_analytic hK)⟩

end Maxima

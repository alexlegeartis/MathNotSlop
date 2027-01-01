import Core
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Set

open BigOperators MeasureTheory Set
namespace JuilletDiamond
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def lower (s t : ℝ) : ℝ := s*(3/2+t/2)
def upper (s t : ℝ) : ℝ := 1+s/2+2*t-s*t/2
def UnitInterval (s : ℝ) : Prop := 0 ≤ s ∧ s ≤ 1

theorem square_lower_le_upper {s t : ℝ} (hs : UnitInterval s) (ht : UnitInterval t) :
    lower s t ≤ upper s t := by
  rcases hs with ⟨h0,h1⟩
  rcases ht with ⟨t0,t1⟩
  unfold lower upper
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1+t by linarith)]

theorem square_lower_mono {s t s' t' : ℝ} (hs : UnitInterval s)
    (ht : UnitInterval t) (hs' : UnitInterval s') (ht' : UnitInterval t')
    (hss : s ≤ s') (htt : t ≤ t') : lower s t ≤ lower s' t' := by
  unfold lower
  exact mul_le_mul hss (by linarith) (by linarith [ht.1]) hs'.1

theorem square_upper_mono {s t s' t' : ℝ} (hs : UnitInterval s)
    (ht : UnitInterval t) (hs' : UnitInterval s') (ht' : UnitInterval t')
    (hss : s ≤ s') (htt : t ≤ t') : upper s t ≤ upper s' t' := by
  unfold upper
  nlinarith [mul_nonneg (sub_nonneg.mpr hss) (sub_nonneg.mpr ht.2),
    mul_nonneg (sub_nonneg.mpr htt) (show 0 ≤ 4-s' by linarith [hs'.2])]

theorem square_lower_lipschitz {s t s' t' : ℝ} (hs : UnitInterval s)
    (ht : UnitInterval t) (hs' : UnitInterval s') (ht' : UnitInterval t') :
    |lower s t - lower s' t'| ≤ 2*(|s-s'|+|t-t'|) := by
  have heq : lower s t - lower s' t' =
      (s-s')*(3/2+t/2) + (t-t')*(s'/2) := by unfold lower; ring
  rw [heq]
  calc
    _ ≤ |(s-s')*(3/2+t/2)| + |(t-t')*(s'/2)| := abs_add_le _ _
    _ = |s-s'| *(3/2+t/2) + |t-t'| *(s'/2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 3/2+t/2 by linarith [ht.1]),
       abs_of_nonneg (show 0 ≤ s'/2 by linarith [hs'.1])]
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left (show 3/2+t/2 ≤ 2 by linarith [ht.2]) (abs_nonneg (s-s'))
      have h2 := mul_le_mul_of_nonneg_left (show s'/2 ≤ 2 by linarith [hs'.2]) (abs_nonneg (t-t'))
      linarith

theorem square_upper_lipschitz {s t s' t' : ℝ} (hs : UnitInterval s)
    (ht : UnitInterval t) (hs' : UnitInterval s') (ht' : UnitInterval t') :
    |upper s t - upper s' t'| ≤ 2*(|s-s'|+|t-t'|) := by
  have heq : upper s t - upper s' t' =
      (s-s')*(1/2-t/2) + (t-t')*(2-s'/2) := by unfold upper; ring
  rw [heq]
  calc
    _ ≤ |(s-s')*(1/2-t/2)| + |(t-t')*(2-s'/2)| := abs_add_le _ _
    _ = |s-s'| *(1/2-t/2) + |t-t'| *(2-s'/2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1/2-t/2 by linarith [ht.2]),
       abs_of_nonneg (show 0 ≤ 2-s'/2 by linarith [hs'.2])]
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left (show 1/2-t/2 ≤ 2 by linarith [ht.1]) (abs_nonneg (s-s'))
      have h2 := mul_le_mul_of_nonneg_left (show 2-s'/2 ≤ 2 by linarith [hs'.1]) (abs_nonneg (t-t'))
      linarith

theorem stochastic_square_corners :
    lower 0 0 = 0 ∧ upper 0 0 = 1 ∧
    lower 1 0 = 3/2 ∧ upper 1 0 = 3/2 ∧
    lower 0 1 = 0 ∧ upper 0 1 = 3 ∧
    lower 1 1 = 2 ∧ upper 1 1 = 3 := by norm_num [lower, upper]

/-- A finite atomic law, with arbitrary (possibly repeated) real atoms.
We use its literal measure of weighted Dirac masses. -/
def atomicLaw {I : Type} (v : I → ℝ) (w : I → ℝ) : Measure ℝ :=
  Measure.sum (fun i : I => ENNReal.ofReal (w i) • Measure.dirac (v i))
def TwoLaw (x y : ℝ) : Measure ℝ := atomicLaw (![x,y] : Fin 2 → ℝ) (fun _ => 1/2)

def thetaNeg (x : ℝ) : ℝ := x/(1+x)
def thetaPos (x : ℝ) : ℝ := 1/(1+x)
theorem theta_pos_pos {x : ℝ} (hx : 0 ≤ x) : 0 < thetaPos x := by
  unfold thetaPos; positivity
theorem theta_neg_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ thetaNeg x := by
  unfold thetaNeg; positivity
theorem theta_neg_pos {x : ℝ} (hx : 0 < x) : 0 < thetaNeg x := by
  unfold thetaNeg; positivity
theorem theta_sum {x : ℝ} (hx : 0 ≤ x) : thetaNeg x + thetaPos x = 1 := by
  unfold thetaNeg thetaPos
  field_simp
  ring
theorem theta_mean (x : ℝ) : thetaNeg x = x * thetaPos x := by
  unfold thetaNeg thetaPos
  ring
theorem theta_times {x : ℝ} (hx : 0 ≤ x) : (1+x)*thetaPos x = 1 := by
  unfold thetaPos
  field_simp
def theta (x : ℝ) : Measure ℝ := atomicLaw (![(-1),x] : Fin 2 → ℝ) (![thetaNeg x, thetaPos x] : Fin 2 → ℝ)

def mixVal (x y : ℝ) : Fin 3 → ℝ := ![-1,x,y]
def qlow (q : ℝ) : ℝ := min q (1/2)
def qhigh (q : ℝ) : ℝ := q - qlow q
def shadowW (x y q : ℝ) : Fin 3 → ℝ :=
  ![qlow q*thetaNeg x + qhigh q*thetaNeg y, qlow q*thetaPos x, qhigh q*thetaPos y]
def fullW (x y : ℝ) : Fin 3 → ℝ := shadowW x y 1
def mixLaw (x y : ℝ) : Measure ℝ := atomicLaw (mixVal x y) (fullW x y)

theorem q_parts {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ qlow q ∧ qlow q ≤ 1/2 ∧ 0 ≤ qhigh q ∧ qhigh q ≤ 1/2 := by
  simp only [qhigh, qlow]
  by_cases h : q ≤ 1/2
  · rw [min_eq_left h]; constructor <;> try linarith
    exact ⟨h,by linarith,by linarith⟩
  · have h' : (1/2 : ℝ) ≤ q := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right h']
    constructor <;> try linarith
    exact ⟨le_rfl,by linarith,by linarith⟩

theorem shadowW_sum {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∑ i, shadowW x y q i) = q := by
  simp [shadowW, Fin.sum_univ_three]
  calc
    _ = qlow q*(thetaNeg x+thetaPos x)+qhigh q*(thetaNeg y+thetaPos y) := by ring
    _ = q := by rw [theta_sum hx, theta_sum hy]; unfold qhigh; ring

theorem shadowW_mean (x y q : ℝ) :
    (∑ i, mixVal x y i * shadowW x y q i) = 0 := by
  simp [shadowW, mixVal, Fin.sum_univ_three, theta_mean x, theta_mean y]
  ring

theorem shadowW_bounds {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ i, 0 ≤ shadowW x y q i ∧ shadowW x y q i ≤ fullW x y i := by
  rcases q_parts hq0 hq1 with ⟨ha, ha', hb, hb'⟩
  have nx := theta_neg_nonneg hx
  have ny := theta_neg_nonneg hy
  have px := (theta_pos_pos hx).le
  have py := (theta_pos_pos hy).le
  intro i
  fin_cases i
  · change 0 ≤ qlow q*thetaNeg x+qhigh q*thetaNeg y ∧
      qlow q*thetaNeg x+qhigh q*thetaNeg y ≤
        qlow 1*thetaNeg x+qhigh 1*thetaNeg y
    norm_num [qlow, qhigh] -- expands min; additional facts below
    constructor
    · exact add_nonneg (mul_nonneg ha nx) (mul_nonneg hb ny)
    · exact add_le_add (mul_le_mul_of_nonneg_right ha' nx) (mul_le_mul_of_nonneg_right hb' ny)
  · change 0 ≤ qlow q*thetaPos x ∧ qlow q*thetaPos x ≤ qlow 1*thetaPos x
    constructor
    · exact mul_nonneg ha px
    · norm_num [qlow]
      exact mul_le_mul_of_nonneg_right ha' px
  · change 0 ≤ qhigh q*thetaPos y ∧ qhigh q*thetaPos y ≤ qhigh 1*thetaPos y
    constructor
    · exact mul_nonneg hb py
    · norm_num [qhigh, qlow]
      exact mul_le_mul_of_nonneg_right hb' py

def qUpper (x y q : ℝ) : ℝ := if q ≤ 0 then 0 else if q ≤ 1/2 then x else y
def qLower (x y q : ℝ) : ℝ := if qUpper x y q = 0 then 0 else -1

/-- Finite atomic formulation of Juillet's equation (3):
the submeasure is dominated by the full law, has the given mass and
mean zero, is supported on the interval with both endpoints attained,
and uses the full mass at every interior atom.
This handles coincident atoms by listing their masses separately. -/
def ShadowCertificate (x y q : ℝ) (w : Fin 3 → ℝ) (l u : ℝ) : Prop :=
  (∀ i, 0 ≤ w i ∧ w i ≤ fullW x y i) ∧
  (∑ i, w i) = q ∧ (∑ i, mixVal x y i * w i) = 0 ∧
  (∀ i, 0 < w i → l ≤ mixVal x y i ∧ mixVal x y i ≤ u) ∧
  (∃ i, 0 < w i ∧ mixVal x y i = l) ∧
  (∃ i, 0 < w i ∧ mixVal x y i = u) ∧
  (∀ i, l < mixVal x y i → mixVal x y i < u → w i = fullW x y i)

theorem q_interval_nested {x y x' y' q : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hxx' : x ≤ x') (hyy' : y ≤ y') :
    qLower x' y' q ≤ qLower x y q ∧ qUpper x y q ≤ qUpper x' y' q := by
  have hu : qUpper x y q ≤ qUpper x' y' q := by
    unfold qUpper
    split <;> try exact le_rfl
    split <;> assumption
  have hnon : 0 ≤ qUpper x y q := by
    unfold qUpper
    split <;> try linarith
    split <;> linarith
  refine ⟨?_, hu⟩
  unfold qLower
  split <;> rename_i hh
  · have hzero : qUpper x y q = 0 := by linarith
    simp [hzero]
  · split <;> norm_num

theorem shadowW_certificate {x y q : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ShadowCertificate x y q (shadowW x y q) (qLower x y q) (qUpper x y q) := by
  have hy : 0 ≤ y := hx.trans hxy
  have hnot : ¬ q ≤ 0 := not_le.mpr hq0
  refine ⟨shadowW_bounds hx hy hq0.le hq1, shadowW_sum hx hy, shadowW_mean x y q, ?_⟩
  by_cases hh : q ≤ 1/2
  · have hlo : qlow q = q := min_eq_left hh
    have hhi : qhigh q = 0 := by unfold qhigh; rw [hlo]; ring
    have hp : 0 < q * thetaPos x := mul_pos hq0 (theta_pos_pos hx)
    by_cases hz : x = 0
    · subst x
      simp only [qLower, qUpper, if_neg hnot, if_pos hh, if_pos rfl, if_true]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i <;> norm_num [mixVal, shadowW, hlo, hhi, thetaNeg, thetaPos]
      · refine ⟨1, ?_, ?_⟩
        · simpa [shadowW, hlo, thetaPos] using hq0
        · simp [mixVal]
      · refine ⟨1, ?_, ?_⟩
        · simpa [shadowW, hlo, thetaPos] using hq0
        · simp [mixVal]
      · intro i h1 h2
        linarith
    · have hnx : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
      have hn : 0 < q * thetaNeg x := mul_pos hq0 (theta_neg_pos hnx)
      simp only [qLower, qUpper, if_neg hnot, if_pos hh, if_neg hz]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hpos
        fin_cases i
        · norm_num [mixVal]; linarith
        · norm_num [mixVal]; linarith
        · norm_num [shadowW, hlo, hhi] at hpos
      · exact ⟨0, by simpa [shadowW, hlo, hhi] using hn, by simp [mixVal]⟩
      · exact ⟨1, by simpa [shadowW, hlo] using hp, by simp [mixVal]⟩
      · intro i hi hj
        fin_cases i <;> simp [mixVal] at hi hj <;> linarith
  · have hqh : (1/2 : ℝ) < q := lt_of_not_ge hh
    have hlo : qlow q = 1/2 := min_eq_right hqh.le
    have hhi : 0 < qhigh q := by unfold qhigh; rw [hlo]; linarith
    have hp : 0 < qhigh q * thetaPos y := mul_pos hhi (theta_pos_pos hy)
    by_cases hz : y = 0
    · have hx0 : x = 0 := by linarith
      subst y; subst x
      simp only [qLower, qUpper, if_neg hnot, if_neg hh, if_pos rfl, if_true]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i <;> norm_num [mixVal, shadowW, hlo, thetaNeg, thetaPos]
      · exact ⟨2, by simpa [shadowW] using hp, by simp [mixVal]⟩
      · exact ⟨2, by simpa [shadowW] using hp, by simp [mixVal]⟩
      · intro i h1 h2; linarith
    · have hny : 0 < y := lt_of_le_of_ne hy (Ne.symm hz)
      have hn0 := mul_nonneg (show 0 ≤ (1/2 : ℝ) by norm_num) (theta_neg_nonneg hx)
      have hn1 := mul_pos hhi (theta_neg_pos hny)
      simp only [qLower, qUpper, if_neg hnot, if_neg hh, if_neg hz]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i _
        fin_cases i
        · change (-1 : ℝ) ≤ -1 ∧ -1 ≤ y
          exact ⟨le_rfl, by linarith⟩
        · change (-1 : ℝ) ≤ x ∧ x ≤ y
          exact ⟨by linarith, hxy⟩
        · change (-1 : ℝ) ≤ y ∧ y ≤ y
          exact ⟨by linarith, le_rfl⟩
      · refine ⟨0, ?_, by simp [mixVal]⟩
        simp [shadowW, hlo]
        linarith
      · exact ⟨2, by simpa [shadowW] using hp, by simp [mixVal]⟩
      · intro i hi hj
        fin_cases i
        · simp [mixVal] at hi
        · change qlow q * thetaPos x = qlow 1 * thetaPos x
          rw [hlo]
          norm_num [qlow]
        · simp [mixVal] at hj

/-- The interval in an atomic ShadowCertificate is unique. This is
proved directly for this family rather than assuming an external shadow
theorem. The endpoints of any measure satisfying Juillet's equation (3)
are therefore the ones just calculated. -/
theorem shadow_interval_unique {x y q : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hq0 : 0 < q) (hq1 : q ≤ 1) {w : Fin 3 → ℝ} {l u : ℝ}
    (h : ShadowCertificate x y q w l u) :
    l = qLower x y q ∧ u = qUpper x y q := by
  have hy := hx.trans hxy
  rcases h with ⟨hb, hmass, hmean, hsup, hl, hu, hint⟩
  have n0 := (hb 0).1
  have n1 := (hb 1).1
  have n2 := (hb 2).1
  simp [Fin.sum_univ_three, mixVal] at hmean
  simp [Fin.sum_univ_three] at hmass
  have hcenter : w 0 = x * w 1 + y * w 2 := by linarith
  have hq : (1+x)*w 1 + (1+y)*w 2 = q := by linarith
  have hB := (hb 1).2
  have hB' : w 1 ≤ (1/2)*thetaPos x := by
    norm_num [fullW, shadowW, qlow, qhigh] at hB
    exact hB
  have hB'' : (1+x)*w 1 ≤ 1/2 := by
    calc
      _ ≤ (1+x)*((1/2)*thetaPos x) :=
        mul_le_mul_of_nonneg_left hB' (by linarith)
      _ = (1/2)*((1+x)*thetaPos x) := by ring
      _ = 1/2 := by rw [theta_times hx, mul_one]
  have hL : -1 ≤ l := by
    obtain ⟨i, _, he⟩ := hl
    fin_cases i <;> simp [mixVal] at he <;> linarith
  have hU : u ≤ y := by
    obtain ⟨i, _, he⟩ := hu
    fin_cases i <;> simp [mixVal] at he <;> linarith
  have low_of_w0 (hp : 0 < w 0) : l = -1 := by
    have hw := (hsup 0 hp).1
    simp [mixVal] at hw
    linarith
  have high_of_w2 (hp : 0 < w 2) : u = y := by
    have hw := (hsup 2 hp).2
    simp [mixVal] at hw
    linarith
  have w2low (hh : q ≤ 1/2) (hstrict : x < y) : w 2 = 0 := by
    by_contra hn
    have hp : 0 < w 2 := lt_of_le_of_ne n2 (Ne.symm hn)
    have hw0 : 0 < w 0 := by
      rw [hcenter]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hx n1) (mul_pos (by linarith) hp)
    have hl' := low_of_w0 hw0
    have hu' := high_of_w2 hp
    have hfull := hint 1 (by simp [mixVal, hl']; linarith) (by simp [mixVal, hu', hstrict])
    have hfull' : w 1 = (1/2)*thetaPos x := by
      norm_num [fullW, shadowW, qlow, qhigh] at hfull
      exact hfull
    have heq : (1+x)*w 1 = 1/2 := by
      rw [hfull']
      calc
        _ = (1/2)*((1+x)*thetaPos x) := by ring
        _ = 1/2 := by rw [theta_times hx, mul_one]
    have hpos : 0 < (1+y)*w 2 := mul_pos (by linarith) hp
    linarith
  have w2high (hh : (1/2 : ℝ) < q) : 0 < w 2 := by
    by_contra hn
    have hz : w 2 = 0 := by linarith
    rw [hz, mul_zero, add_zero] at hq
    linarith
  have lowcase (hflat : y = x ∨ w 2 = 0) :
      l = (if x = 0 then 0 else -1) ∧ u = x := by
    have hc : w 0 = x*(w 1+w 2) := by
      rcases hflat with h | h
      · rw [h] at hcenter
        nlinarith
      · rw [h] at hcenter ⊢
        ring_nf at hcenter ⊢
        exact hcenter
    have hp : 0 < w 1 + w 2 := by
      by_contra hn
      have hz : w 1 + w 2 = 0 := by linarith
      rw [hz, mul_zero] at hc
      linarith
    have hu1 : u ≤ x := by
      obtain ⟨i, hpos, he⟩ := hu
      fin_cases i
      · simp [mixVal] at he; linarith
      · simp [mixVal] at he; linarith
      · simp [mixVal] at he
        change 0 < w 2 at hpos
        rcases hflat with hh | hh <;> linarith
    have hu2 : x ≤ u := by
      by_cases hw1 : 0 < w 1
      · simpa [mixVal] using (hsup 1 hw1).2
      · have hw2 : 0 < w 2 := by linarith
        have h' : y ≤ u := by simpa [mixVal] using (hsup 2 hw2).2
        linarith
    refine ⟨?_, le_antisymm hu1 hu2⟩
    by_cases hz : x = 0
    · have hw0 : w 0 = 0 := by rw [hz, zero_mul] at hc; exact hc
      rw [if_pos hz]
      obtain ⟨i,hpi,hei⟩ := hl
      fin_cases i
      · simp [hw0] at hpi
      · simpa [mixVal, hz] using hei.symm
      · simp [mixVal] at hei
        change 0 < w 2 at hpi
        rcases hflat with hh | hh <;> linarith
    · rw [if_neg hz]
      have hpx : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
      exact low_of_w0 (hc ▸ mul_pos hpx hp)
  have hnot : ¬ q ≤ 0 := not_le.mpr hq0
  by_cases hh : q ≤ 1/2
  · have hflat : y = x ∨ w 2 = 0 := by
      by_cases h' : y = x
      · exact Or.inl h'
      · exact Or.inr (w2low hh (lt_of_le_of_ne hxy (Ne.symm h')))
    simpa only [qLower,qUpper,if_neg hnot,if_pos hh] using lowcase hflat
  · have hp := w2high (lt_of_not_ge hh)
    by_cases hzero : y = 0
    · have h' : y = x := by linarith
      have h'': x = 0 := by linarith
      have hres := lowcase (Or.inl h')
      simpa only [qLower,qUpper,if_neg hnot,if_neg hh,hzero,h'',if_true] using hres
    · have hpy : 0 < y := lt_of_le_of_ne hy (Ne.symm hzero)
      have hw0 : 0 < w 0 := by
        rw [hcenter]
        exact add_pos_of_nonneg_of_pos (mul_nonneg hx n1) (mul_pos hpy hp)
      simpa only [qLower,qUpper,if_neg hnot,if_neg hh,if_neg hzero] using
        (And.intro (low_of_w0 hw0) (high_of_w2 hp))

#print axioms shadowW_certificate
#print axioms shadow_interval_unique
end
end JuilletDiamond


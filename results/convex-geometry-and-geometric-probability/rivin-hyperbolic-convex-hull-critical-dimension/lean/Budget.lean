import Volume
import Family

namespace RH
open MeasureTheory Set
open scoped ENNReal BigOperators

lemma dyad_inv_eq (j:ℕ) : (dyad j)⁻¹=(2:ℝ)^j:=by
  unfold dyad
  rw [←inv_pow]
  norm_num

/-- Box around a plane point with tangential width 3r,
    normal width 10r², height between rq and r. -/
theorem plane_box_bound {m:ℕ} (a:V m) {r q:ℝ} (hr:0<r) (hq:0<q) (hq1:q≤1) :
    hvol m (box a 0 (3*r) (10*r^2) (r*q) r)≤
      ENNReal.ofReal ((120:ℝ)^m*r^m/q^(2*m+1)) := by
  have hql:r*q≤r:=by nlinarith
  apply (hvol_box_le a 0 (by positivity) (by positivity) (mul_pos hr hq) hql).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2*(3*r))^m*(2*(10*r^2))^m*r/(r*q)^(2*m+1) := by
      gcongr
      linarith [mul_nonneg hr.le hq.le]
    _ = _ := by
      have H1: (2*(3*r))^m=(6:ℝ)^m*r^m:=by rw [show 2*(3*r)=6*r by ring,mul_pow]
      have H2: (2*(10*r^2))^m=(20:ℝ)^m*r^(2*m):=by
        rw [show 2*(10*r^2)=20*r^2 by ring,mul_pow,pow_mul]
      rw [H1,H2,mul_pow,pow_succ r,show (120:ℝ)^m=(6:ℝ)^m*20^m by rw [←mul_pow];norm_num]
      field_simp <;> ring

/-- Quadratic-width box in all horizontal directions around an isolated
    ideal point. -/
theorem isolated_box_bound {m:ℕ} (a b:V m) {r q:ℝ} (hr:0<r) (hq:0<q) (hq1:q≤1) :
    hvol m (box a b (10*r^2) (10*r^2) (r*q) r)≤
      ENNReal.ofReal ((400:ℝ)^m*r^(2*m)/q^(2*m+1)) := by
  have hql:r*q≤r:=by nlinarith
  apply (hvol_box_le a b (by positivity) (by positivity) (mul_pos hr hq) hql).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2*(10*r^2))^m*(2*(10*r^2))^m*r/(r*q)^(2*m+1) := by
      gcongr
      linarith [mul_nonneg hr.le hq.le]
    _ = _ := by
      have H:(2*(10*r^2))^m=(20:ℝ)^m*r^(2*m):=by rw [show 2*(10*r^2)=20*r^2 by ring,mul_pow,pow_mul]
      rw [H,mul_pow,pow_succ r,show (400:ℝ)^m=(20:ℝ)^m*20^m by rw [←mul_pow];norm_num]
      field_simp <;> ring

theorem upper_box_bound {m:ℕ} {l:ℝ} (hl:0<l) :
    hvol m (box 0 0 1 1 l (2*l))≤ENNReal.ofReal ((4:ℝ)^m/l^(2*m)) := by
  apply (hvol_box_le (0:V m) 0 (by norm_num) (by norm_num) hl (by linarith)).trans
  apply ENNReal.ofReal_le_ofReal
  rw [show 2*l-l=l by ring,pow_succ l]
  norm_num
  rw [←mul_pow]
  field_simp <;> ring <;> exact le_rfl

lemma finite_index_bound {m:ℕ} {ι:Type*} [Fintype ι] {C:ℝ≥0∞}
    (A:ι→Set (H m)) (h:∀ i,hvol m (A i)≤C) :
    hvol m (⋃ i,A i)≤(Fintype.card ι:ℝ≥0∞)*C := by
  calc
    _≤∑' i,hvol m (A i):=measure_iUnion_le _
    _≤∑' i:ι,C:=ENNReal.tsum_le_tsum h
    _=_:=by rw [tsum_fintype]; simp

/-- The exponentially small scale of each component compensates exactly
    for its possibly long dyadic block of heights. -/
lemma component_budget {m:ℕ} (hm:0<m) (n j:ℕ) :
    ((Fintype.card (Word m (n+2) j)):ℝ) *
      ((120:ℝ)^m*(width m n j)^m/(dyad (n+2))^(2*m+1))
    ≤ (120:ℝ)^m*dyad n*dyad j := by
  let L:=n+2
  let A:=startExp m n
  let E:ℕ:=(L-1)*m*j
  let B:ℕ:=L*(2*m+1)
  have hc : ((Fintype.card (Word m (n+2) j)):ℝ)=(2:ℝ)^E := by
    rw [word_card]; push_cast; rfl
  have hwidth : width m n j=dyad (A+L*j):=width_eq m n j
  have hqinv : ((dyad (n+2))^(2*m+1))⁻¹=(2:ℝ)^B:=by
    rw [←dyad_mul,dyad_inv_eq]
  have hA:A=B+n:=by unfold A B L startExp; ring
  have hAm:A≤A*m:=by
    have H:1≤m:=by omega
    simpa using Nat.mul_le_mul_left A H
  have hjm:j≤m*j:=by
    have H:1≤m:=by omega
    simpa using Nat.mul_le_mul_right j H
  have hLm:L*j*m=E+m*j:=by
    have hL:L=L-1+1:=by unfold L; omega
    calc
      L*j*m=(L-1+1)*j*m:=by rw [←hL]
      _=E+m*j:=by unfold E; ring
  have hExp:E+B+n+j≤(A+L*j)*m:=by
    rw [Nat.add_mul,hLm]
    omega
  have hDy:=dyad_antitone hExp
  have hc2 : (2:ℝ)^(E+B)*dyad (E+B)=1:=by rw [mul_comm,dyad_inv]
  calc
    _=(120:ℝ)^m*((2:ℝ)^(E+B)*dyad ((A+L*j)*m)):=by
      rw [hc,hwidth,←dyad_mul,div_eq_mul_inv,hqinv,pow_add]
      ring
    _≤(120:ℝ)^m*((2:ℝ)^(E+B)*dyad (E+B+n+j)):=by gcongr
    _=(120:ℝ)^m*dyad n*dyad j:=by
      rw [dyad_add (E+B+n) j,dyad_add (E+B) n]
      calc
        _=(120:ℝ)^m*((2^(E+B)*dyad (E+B))*dyad n*dyad j):=by ring
        _=_:=by rw [hc2]; ring

lemma half_pow_bound {m:ℕ} (hm:0<m) (k:ℕ) : (dyad k)^m≤dyad k:=by
  rw [←dyad_mul]
  apply dyad_antitone
  have H:1≤m:=by omega
  simpa using Nat.mul_le_mul_left k H
lemma half_pow_bound2 {m:ℕ} (hm:0<m) (k:ℕ) : (dyad k)^(2*m)≤dyad k:=by
  apply half_pow_bound (by omega : 0<2*m)

lemma dyad_ofReal (n:ℕ) : ENNReal.ofReal (dyad n)=(1/2:ℝ≥0∞)^n:=by
  unfold dyad
  rw [ENNReal.ofReal_pow (by norm_num : 0≤(1/2:ℝ)), ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
  norm_num

/-- A single component-depth cover has finite measure budget; summing
    over both indices is now a product of two fixed geometric series. -/
lemma double_budget_finite (C:ℝ≥0∞) (hC:C<⊤) :
    (∑' n:ℕ,∑' j:ℕ,C*(1/2:ℝ≥0∞)^n*(1/2:ℝ≥0∞)^j)<⊤:=by
  have he:∀ n:ℕ,(∑' j:ℕ,C*(1/2:ℝ≥0∞)^n*(1/2:ℝ≥0∞)^j)=
      (C*(∑' j:ℕ,(1/2:ℝ≥0∞)^j))*(1/2:ℝ≥0∞)^n:=by
    intro n
    rw [ENNReal.tsum_mul_left]
    ring
  simp_rw [he]
  apply geo_half_finite
  exact ENNReal.mul_lt_top hC (tsum_geometric_lt_top.mpr (by norm_num))

end RH

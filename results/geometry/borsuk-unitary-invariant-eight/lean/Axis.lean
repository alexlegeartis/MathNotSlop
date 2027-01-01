import Phase
open scoped BigOperators
open Set
namespace Borsuk8

def Bad (r : ℝ) (u : Vec) : Prop := unit u ∧ ∀ j k : I, bank r u j k ≤ (1+r^2)/2
def Near (u : Vec) (i : I) : Prop := ‖u (nxt i)‖+‖u (nxt2 i)‖ < 1/10

theorem bad_one_ineq {u : Vec} (h : Bad 1 u) :
    ‖u 0‖*‖u 1‖ ≤ ‖u 2‖^2 ∧
    ‖u 1‖*‖u 2‖ ≤ ‖u 0‖^2 ∧
    ‖u 2‖*‖u 0‖ ≤ ‖u 1‖^2 := by
  obtain ⟨k0,h0⟩ := bank_max 1 (by norm_num) u 0
  obtain ⟨k1,h1⟩ := bank_max 1 (by norm_num) u 1
  obtain ⟨k2,h2⟩ := bank_max 1 (by norm_num) u 2
  have e0 := h0.trans (h.2 0 k0)
  have e1 := h1.trans (h.2 1 k1)
  have e2 := h2.trans (h.2 2 k2)
  norm_num [nxt0,nxt1,nxt2_eq] at e0 e1 e2
  have hn := norm_sum h.1
  exact ⟨by linarith,by linarith,by linarith⟩

theorem min_amplitude {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c)
    (hbc : b*c ≤ a^2) : b=a ∧ c=a := by
  constructor
  · by_contra! h
    have hlt : a<b := lt_of_le_of_ne hab (Ne.symm h)
    have h1 := mul_lt_mul_of_pos_right hlt ha
    have h2 := mul_le_mul_of_nonneg_left hac (by linarith : 0≤b)
    nlinarith
  · by_contra! h
    have hlt : a<c := lt_of_le_of_ne hac (Ne.symm h)
    have h1 := mul_lt_mul_of_pos_left hlt ha
    have h2 := mul_le_mul_of_nonneg_right hab (by linarith : 0≤c)
    nlinarith

theorem amplitudes_equal {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h0 : a*b ≤ c^2) (h1 : b*c ≤ a^2) (h2 : c*a ≤ b^2) :
    a=b ∧ b=c := by
  rcases le_total a b with hab | hba
  · rcases le_total a c with hac | hca
    · obtain ⟨e1,e2⟩ := min_amplitude ha hab hac h1
      exact ⟨e1.symm,e1.trans e2.symm⟩
    · obtain ⟨e1,e2⟩ := min_amplitude hc hca (hca.trans hab) h0
      exact ⟨e1.trans e2.symm,e2⟩
  · rcases le_total b c with hbc | hcb
    · obtain ⟨e1,e2⟩ := min_amplitude hb hbc hba h2
      exact ⟨e2,e1.symm⟩
    · obtain ⟨e1,e2⟩ := min_amplitude hc (hcb.trans hba) hcb h0
      exact ⟨e1.trans e2.symm,e2⟩

theorem bad_one_axis {u : Vec} (h : Bad 1 u) :
    ∃ i : I, ‖u (nxt i)‖=0 ∧ ‖u (nxt2 i)‖=0 := by
  obtain ⟨h0,h1,h2⟩ := bad_one_ineq h
  have hnorm0 := norm_nonneg (u 0)
  have hnorm1 := norm_nonneg (u 1)
  have hnorm2 := norm_nonneg (u 2)
  by_cases z0 : ‖u 0‖=0
  · have hh : ‖u 1‖*‖u 2‖=0 := by rw [z0] at h1; nlinarith [mul_nonneg hnorm1 hnorm2]
    rcases mul_eq_zero.mp hh with z1|z2
    · exact ⟨2,by simpa [nxt2_eq] using z0,by simpa [nxt2,nxt2_eq,nxt0] using z1⟩
    · exact ⟨1,by simpa [nxt1] using z2,by simpa [nxt2,nxt1,nxt2_eq] using z0⟩
  by_cases z1 : ‖u 1‖=0
  · have hh : ‖u 2‖*‖u 0‖=0 := by rw [z1] at h2; nlinarith [mul_nonneg hnorm2 hnorm0]
    have z2 := (mul_eq_zero.mp hh).resolve_right z0
    exact ⟨0,by simpa [nxt0] using z1,by simpa [nxt2,nxt0,nxt1] using z2⟩
  by_cases z2 : ‖u 2‖=0
  · have hh : ‖u 0‖*‖u 1‖=0 := by rw [z2] at h0; nlinarith [mul_nonneg hnorm0 hnorm1]
    exact False.elim ((mul_eq_zero.mp hh).elim z0 z1)
  have p0 := lt_of_le_of_ne hnorm0 (Ne.symm z0)
  have p1 := lt_of_le_of_ne hnorm1 (Ne.symm z1)
  have p2 := lt_of_le_of_ne hnorm2 (Ne.symm z2)
  obtain ⟨e01,e12⟩ := amplitudes_equal p0 p1 p2 h0 h1 h2
  have hn := norm_sum h.1
  have ph : ∀ j k : I, phase (pairZ u j) k ≤ ‖pairZ u j‖/2 := by
    intro j k
    have hb := h.2 j k
    rw [bank] at hb
    norm_num at hb
    rw [pairZ_norm]
    have e02 := e01.trans e12
    fin_cases j
    · change phase (pairZ u 0) k ≤ ‖u 0‖*‖u 1‖/2
      change ‖u 0‖^2+‖u 1‖^2+2*phase (pairZ u 0) k ≤ 1 at hb
      rw [← e01,← e02] at hn
      rw [← e01] at hb ⊢
      linarith
    · change phase (pairZ u 1) k ≤ ‖u 1‖*‖u 2‖/2
      change ‖u 1‖^2+‖u 2‖^2+2*phase (pairZ u 1) k ≤ 1 at hb
      rw [e01,← e12] at hn
      rw [← e12] at hb ⊢
      linarith
    · change phase (pairZ u 2) k ≤ ‖u 2‖*‖u 0‖/2
      change ‖u 2‖^2+‖u 0‖^2+2*phase (pairZ u 2) k ≤ 1 at hb
      rw [e01,e12] at hn
      rw [e02] at hb ⊢
      linarith
  have pp0 := phase_equality (pairZ u 0) (ph 0)
  have pp1 := phase_equality (pairZ u 1) (ph 1)
  have pp2 := phase_equality (pairZ u 2) (ph 2)
  have prodZ : pairZ u 0*pairZ u 1*pairZ u 2 =
      ((‖u 0‖^2*‖u 1‖^2*‖u 2‖^2 : ℝ):ℂ) := by
    simp only [pairZ,nxt0,nxt1,nxt2_eq]
    calc
      _ = (u 0*star (u 0))*(u 1*star (u 1))*(u 2*star (u 2)) := by ring
      _ = _ := by
        simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul]
  have e : (pairZ u 0*pairZ u 1*pairZ u 2)^3 =
      -((‖pairZ u 0‖^3*‖pairZ u 1‖^3*‖pairZ u 2‖^3 : ℝ):ℂ) := by
    rw [mul_pow,mul_pow,pp0,pp1,pp2]
    push_cast
    ring
  rw [prodZ] at e
  have ec : (‖u 0‖^2*‖u 1‖^2*‖u 2‖^2)^3 =
      -(‖pairZ u 0‖^3*‖pairZ u 1‖^3*‖pairZ u 2‖^3) := by
    exact_mod_cast e
  have pos : 0 < (‖u 0‖^2*‖u 1‖^2*‖u 2‖^2)^3 := by positivity
  have neg : 0 ≤ ‖pairZ u 0‖^3*‖pairZ u 1‖^3*‖pairZ u 2‖^3 := by positivity
  exfalso
  linarith

theorem norm_sum_cycle {u : Vec} (hu : unit u) (i : I) :
    ‖u i‖^2+‖u (nxt i)‖^2+‖u (nxt2 i)‖^2=1 := by
  have h := norm_sum hu
  fin_cases i
  · change ‖u 0‖^2+‖u 1‖^2+‖u 2‖^2=1; exact h
  · change ‖u 1‖^2+‖u 2‖^2+‖u 0‖^2=1; linarith
  · change ‖u 2‖^2+‖u 0‖^2+‖u 1‖^2=1; linarith

theorem no_near_bad {r : ℝ} (hr : 1<r) (hr2 : r≤2) {u : Vec} (h : Bad r u) (i : I) :
    ¬ Near u i := by
  intro hn
  let A := ‖u i‖
  let x := ‖u (nxt2 i)‖
  let y := ‖u (nxt i)‖
  have hA0 : 0≤A := norm_nonneg _
  have hx0 : 0≤x := norm_nonneg _
  have hy0 : 0≤y := norm_nonneg _
  have hxy : x+y<1/10 := by
    change y+x<1/10 at hn
    linarith
  have hs : A^2+x^2+y^2=1 := by
    have hh := norm_sum_cycle h.1 i
    dsimp [A,x,y]; linarith
  have hA : 1/2≤A := by
    have hq : (x+y)^2 ≤ (1/10:ℝ)^2 := by
      nlinarith [mul_nonneg (show 0≤1/10-(x+y) by linarith) (show 0≤1/10+x+y by linarith)]
    have hq2 := mul_nonneg hx0 hy0
    by_contra! hh
    have hh2 := mul_nonneg (show 0≤1/2-A by linarith) (show 0≤1/2+A by linarith)
    nlinarith
  obtain ⟨k,hk⟩ := bank_max r (by linarith) u i
  obtain ⟨l,hl⟩ := bank_max r (by linarith) u (nxt2 i)
  have e1 := hk.trans (h.2 i k)
  have e2 := hl.trans (h.2 (nxt2 i) l)
  rw [nxt_cycle] at e2
  change A^2+r^2*y^2+r*A*y ≤ (1+r^2)/2 at e1
  change x^2+r^2*A^2+r*x*A ≤ (1+r^2)/2 at e2
  have ep : 0 ≤ x+y := by linarith
  rcases eq_or_lt_of_le ep with e | e
  · have ex : x=0 := by linarith
    have ey : y=0 := by linarith
    rw [ex,ey] at hs
    have hAsq : A^2=1 := by nlinarith
    rw [ex,hAsq] at e2
    have hrq : 1<r^2 := by nlinarith
    nlinarith
  · have hrp : 0<r := by linarith
    have hden : 0<1+r^2 := by positivity
    have hsq : x^2+y^2 < (x+y)/10 := by
      have hh := mul_pos e (show 0<1/10-(x+y) by linarith)
      nlinarith [mul_nonneg hx0 hy0]
    have hden5 : 1+r^2 ≤ 5 := by nlinarith [mul_nonneg (show 0≤2-r by linarith) (show 0≤2+r by linarith)]
    have hcoef : (1+r^2)/10 ≤ r*A := by
      have h := mul_le_mul (show (1:ℝ)≤r by linarith) hA (by norm_num : (0:ℝ)≤1/2) hrp.le
      linarith
    have hc1 := mul_lt_mul_of_pos_left hsq hden
    have hc2 := mul_le_mul_of_nonneg_right hcoef ep
    have hmul := congrArg (fun t : ℝ => (1+r^2)*t) hs
    have hx2 := _root_.sq_nonneg x
    have hy2 := mul_nonneg (_root_.sq_nonneg r) (_root_.sq_nonneg y)
    nlinarith

end Borsuk8

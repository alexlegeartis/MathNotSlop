import Bounds
import Crossing

namespace FromHH
open Set Filter

noncomputable def expJet (l : ℝ) : Jet := fun j x ↦ l^j*Real.exp (l*x)

theorem expJet_deriv (l : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (expJet l j) (expJet l (j+1) x) x := by
  have h := (((hasDerivAt_id x).const_mul l).exp).const_mul (l^j)
  change HasDerivAt (expJet l j) (l^j*(Real.exp (l*x)*(l*1))) x at h
  have he : l^j*(Real.exp (l*x)*(l*1))=expJet l (j+1) x := by unfold expJet; rw [pow_succ]; ring
  rwa [he] at h

theorem expJet_smooth (l : ℝ) : Smooth (expJet l) := fun j x _ ↦
  (expJet_deriv l j x).hasDerivWithinAt

theorem expJet_nonneg {l : ℝ} (hl : 0≤l) : NonnegHigh (expJet l) := by
  intro j hj x hx; unfold expJet; positivity

theorem exp_zero_nested : Nested (expJet 0) := by
  intro k hk
  refine ⟨lower_nested _ (expJet_smooth 0) (expJet_nonneg le_rfl) hk,?_⟩
  rw [←sub_nonneg,upper_step _ hk]
  have h1 : 2*k-1≠0 := by omega
  have h2 : 2*k≠0 := by omega
  have h3 : 2*(k+1)-1≠0 := by omega
  simp [expJet,h1,h2,h3]

theorem exp_ratio (k : ℕ) (l : ℝ) : r k*l^2/q k=l^2/(4*((k:ℝ)+1)*(2*(k:ℝ)+3)) := by
  unfold r q; field_simp; ring

theorem exp_diff (l : ℝ) {k : ℕ} (hk : 1≤k) :
    U (expJet l) k-U (expJet l) (k+1)=
      (d k*l^(2*k-1)*Real.exp (l*b k)/a k)*
      (Real.exp (l*a k)-1-l*a k*Real.exp (beta k*(l*a k))-
        (r k*l^2/q k)*(Real.exp (l*a k)-Real.exp (beta k*(l*a k)))) := by
  rw [upper_step _ hk]
  simp only [expJet,mul_one]
  have h1 : 2*k=(2*k-1)+1 := by omega
  have h2 : 2*(k+1)-1=(2*k-1)+2 := by omega
  have hE : Real.exp l=Real.exp (l*b k)*Real.exp (l*a k) := by
    rw [←Real.exp_add]; congr 1; unfold b; ring
  have hF : Real.exp (l*b (k+1))=Real.exp (l*b k)*Real.exp (beta k*(l*a k)) := by
    rw [←Real.exp_add,b_shift]; congr 1; ring
  have hp1 : l^(2*k)=l^(2*k-1)*l := by
    conv_lhs => rw [h1]
    rw [pow_add,pow_one]
  have hp2 : l^(2*(k+1)-1)=l^(2*k-1)*l^2 := by
    conv_lhs => rw [h2]
    rw [pow_add]
  rw [hE,hF,hp1,hp2,a_succ]
  field_simp [ne_of_gt (a_pos k),ne_of_gt (q_pos k)] <;> ring

theorem exp_upper_iff {l : ℝ} (hl : 0<l) {k : ℕ} (hk : 1≤k) :
    U (expJet l) (k+1)≤U (expJet l) k ↔
    l^2/(4*((k:ℝ)+1)*(2*(k:ℝ)+3))≤T (l*a k) (beta k) := by
  rw [←sub_nonneg,exp_diff l hk,exp_ratio]
  have hfac : 0<d k*l^(2*k-1)*Real.exp (l*b k)/a k := by
    exact div_pos (mul_pos (mul_pos (d_pos k) (pow_pos hl _)) (Real.exp_pos _)) (a_pos k)
  rw [mul_nonneg_iff_of_pos_left hfac]
  have hx : 0<l*a k := mul_pos hl (a_pos k)
  have hb : beta k<1 := by linarith [beta_le_quarter hk]
  rw [T_identity hx hb]
  have hden : 0<Real.exp (l*a k)-Real.exp (beta k*(l*a k)) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))
  rw [le_div_iff₀ hden]
  constructor <;> intro H <;> nlinarith

theorem first_iff {l : ℝ} (hl : 0<l) : U (expJet l) 2≤U (expJet l) 1 ↔ 0≤F (l/2) := by
  rw [exp_upper_iff hl (k:=1) (by omega),a_one]
  have hb : beta 1=1/4 := by norm_num [beta,q]
  rw [hb,F_compare (by positivity)]
  norm_num
  ring_nf

theorem sqrt10_double : 2*Real.sqrt 10=Real.sqrt 40 := by
  rw [show (40:ℝ)=(2:ℝ)^2*10 by norm_num, Real.sqrt_mul (by positivity),Real.sqrt_sq_eq_abs]
  norm_num

/-- The unique cutoff in the literal equation of the source note. -/
def Cutoff (L : ℝ) : Prop := 0<L ∧ L<Real.sqrt 40 ∧ L^2/40=T (L/2) (1/4)

theorem cutoff_exists : ∃ L, Cutoff L := by
  obtain ⟨t,ht,htlt,htzero⟩ := root_exists
  refine ⟨2*t,by positivity,by rw [←sqrt10_double]; linarith,?_⟩
  have hT := T_identity ht (B:=1/4) (by norm_num)
  have hden : 0<Real.exp t-Real.exp ((1/4:ℝ)*t) := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have e : (2*t)/2=t := by ring
  rw [e,hT]
  apply (eq_div_iff hden.ne').2
  unfold F at htzero
  have he : t/4=(1/4:ℝ)*t := by ring
  rw [he] at htzero
  nlinarith

theorem cutoff_root {L : ℝ} (h : Cutoff L) : F (L/2)=0 := by
  have hx : 0<L/2 := by linarith [h.1]
  have he := h.2.2
  rw [T_identity hx (by norm_num)] at he
  have hden : 0<Real.exp (L/2)-Real.exp ((1/4:ℝ)*(L/2)) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have H := (eq_div_iff hden.ne').1 he
  unfold F
  have e : (L/2)/4=(1/4:ℝ)*(L/2) := by ring
  rw [e]
  nlinarith

theorem cutoff_unique : ∃! L, Cutoff L := by
  obtain ⟨L,hL⟩ := cutoff_exists
  refine ⟨L,hL,?_⟩
  intro t ht
  have hL0 : 0<L/2 := by linarith [hL.1]
  have ht0 : 0<t/2 := by linarith [ht.1]
  have h1 := (root_sign hL0 (cutoff_root hL) ht0).1 (show 0≤F (t/2) by rw [cutoff_root ht])
  have h2 := (root_sign ht0 (cutoff_root ht) hL0).1 (show 0≤F (L/2) by rw [cutoff_root hL])
  linarith

theorem exp_range {L : ℝ} (h : Cutoff L) {l : ℝ} (hl : 0≤l) :
    Nested (expJet l) ↔ l≤L := by
  by_cases he : l=0
  · subst l; exact iff_of_true exp_zero_nested h.1.le
  have hl' : 0<l := lt_of_le_of_ne hl (Ne.symm he)
  have hL0 : 0<L/2 := by linarith [h.1]
  have hl0 : 0<l/2 := by positivity
  have hfirst : U (expJet l) 2≤U (expJet l) 1 ↔ l≤L := by
    rw [first_iff hl',root_sign hL0 (cutoff_root h) hl0]
    constructor <;> intro hh <;> linarith
  constructor
  · intro hn; exact hfirst.mp (hn 1 (by omega)).2
  · intro hh k hk
    refine ⟨lower_nested _ (expJet_smooth l) (expJet_nonneg hl) hk,?_⟩
    by_cases h1 : k=1
    · subst k; exact hfirst.mpr hh
    · exact (exp_upper_iff hl' hk).mpr (later_steps (by omega) hl' (hh.trans h.2.1.le))

theorem exp_violates_first {L l : ℝ} (h : Cutoff L) (hl : L<l) :
    U (expJet l) 1 < U (expJet l) 2 := by
  have hp : 0<l := h.1.trans hl
  apply lt_of_not_ge
  intro H
  have H' := (first_iff hp).1 H
  have hs := (root_sign (by linarith [h.1] : 0<L/2) (cutoff_root h) (by positivity : 0<l/2)).1 H'
  linarith

end FromHH

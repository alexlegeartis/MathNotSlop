import Base
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
noncomputable section
open Finset Set Filter Topology
open scoped BigOperators Classical
namespace DS

theorem bern_z {q : ℝ} (hq : 1≤q) (z : ℤ) :
    1+(z:ℝ)*(q-1)≤q^z := by
  cases z with
  | ofNat n =>
    simpa using one_add_mul_sub_le_pow (by linarith : -1≤q) n
  | negSucc n =>
    have hq0 : 0<q := by linarith
    have hi : 0<q⁻¹ := inv_pos.mpr hq0
    have h : 1-q≤q⁻¹-1 := by
      apply (le_of_mul_le_mul_right ?_ hq0)
      rw [sub_mul,one_mul,sub_mul,inv_mul_cancel₀ hq0.ne']
      nlinarith [sq_nonneg (q-1)]
    have hb := one_add_mul_sub_le_pow (by linarith : -1≤q⁻¹) (n+1)
    have hc := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (n+1))
    rw [zpow_negSucc,←inv_pow]
    push_cast at hb hc ⊢
    linarith

theorem support_z {q : ℝ} (hq : 1≤q) (z b : ℤ) :
    q^b+((z:ℝ)-(b:ℝ))*(q-1)*q^b≤q^z := by
  have hq0 : 0<q := by linarith
  have h := mul_le_mul_of_nonneg_right (bern_z hq (z-b)) (zpow_pos hq0 b).le
  rw [←zpow_add₀ hq0.ne',sub_add_cancel] at h
  push_cast at h
  linarith

theorem support_sum {ι : Type*} (S : Finset ι) (z : ι→ℤ) {q : ℝ} (hq : 1≤q) (b : ℤ) :
    (S.card:ℝ)*q^b+((∑ i∈S,(z i:ℝ))-(S.card:ℝ)*(b:ℝ))*(q-1)*q^b ≤ ∑ i∈S,q^(z i) := by
  have h := Finset.sum_le_sum (s:=S) (fun i _=>support_z hq (z i) b)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.sum_mul,←Finset.sum_mul,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h
  exact h

theorem zpow_exp {q : ℝ} (hq : 0<q) (z : ℤ) : q^z=Real.exp (Real.log q*z) := by
  rw [←Real.rpow_intCast,Real.rpow_def_of_pos hq]
theorem scalar_conv {p q : ℝ} (hp : 1<p) (hpq : p≤q) (z : ℤ) :
    p^z ≤ (Real.log p / Real.log q)*q^z+(1-Real.log p / Real.log q) := by
  have hq : 1<q := hp.trans_le hpq
  have hlp := Real.log_pos hp
  have hlq := Real.log_pos hq
  let a := Real.log p / Real.log q
  have ha : 0≤a := (div_pos hlp hlq).le
  have ha1 : a≤1 := (div_le_one₀ hlq).mpr (Real.log_le_log (by linarith) hpq)
  have he : a*(Real.log q*(z:ℝ))+(1-a)*0=Real.log p*(z:ℝ) := by
    unfold a
    field_simp [hlq.ne'] <;> ring
  have hh := convexOn_exp.2 (Set.mem_univ (Real.log q*(z:ℝ))) (Set.mem_univ (0:ℝ))
    ha (sub_nonneg.mpr ha1) (by ring : a+(1-a)=1)
  simp only [smul_eq_mul,Real.exp_zero,mul_one,he,←zpow_exp (by linarith : 0<q),←zpow_exp (by linarith : 0<p)] at hh
  exact hh

theorem sum_transfer {ι : Type*} (S : Finset ι) (z : ι→ℤ) {p q : ℝ} (hp : 1<p) (hpq : p≤q)
    (h : (S.card:ℝ)≤∑ i∈S,p^(z i)) :
    (S.card:ℝ)≤∑ i∈S,q^(z i) := by
  let a := Real.log p / Real.log q
  have ha : 0<a := div_pos (Real.log_pos hp) (Real.log_pos (hp.trans_le hpq))
  have hh := Finset.sum_le_sum (s:=S) (fun i _=>scalar_conv hp hpq (z i))
  change (∑ i∈S,p^(z i))≤∑ i∈S,(a*q^(z i)+(1-a)) at hh
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hh
  apply (le_of_mul_le_mul_left ?_ ha)
  linarith

theorem sum_transfer_strict {ι : Type*} (S : Finset ι) (z : ι→ℤ) {p q : ℝ} (hp : 1<p) (hpq : p≤q)
    (h : (S.card:ℝ)<∑ i∈S,p^(z i)) :
    (S.card:ℝ)<∑ i∈S,q^(z i) := by
  let a := Real.log p / Real.log q
  have ha : 0<a := div_pos (Real.log_pos hp) (Real.log_pos (hp.trans_le hpq))
  have hh := Finset.sum_le_sum (s:=S) (fun i _=>scalar_conv hp hpq (z i))
  change (∑ i∈S,p^(z i))≤∑ i∈S,(a*q^(z i)+(1-a)) at hh
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hh
  apply (lt_of_mul_lt_mul_left ?_ ha.le)
  linarith

theorem score_transfer {α : Type*} [Fintype α] [PartialOrder α] {p q : ℝ}
    (hp : 1<p) (hpq : p≤q) (h : (Fintype.card α:ℝ)≤score p α) :
    (Fintype.card α:ℝ)≤score q α := by
  simpa [score] using sum_transfer (Finset.univ : Finset α) delta hp hpq (by simpa [score] using h)
theorem score_transfer_strict {α : Type*} [Fintype α] [PartialOrder α] {p q : ℝ}
    (hp : 1<p) (hpq : p≤q) (h : (Fintype.card α:ℝ)<score p α) :
    (Fintype.card α:ℝ)<score q α := by
  simpa [score] using sum_transfer_strict (Finset.univ : Finset α) delta hp hpq (by simpa [score] using h)

def p0 : ℝ := 5/4
def p1 : ℝ := 127/100
theorem pay_step {q t : ℝ} {d b : ℕ} (hq : 1≤q)
    (hp : t+d≤t*q^(d+b)) (hg : 1≤(q-1)*(t+d)) :
    t+((d+1:ℕ):ℝ)≤t*q^(d+1+b) := by
  have H := mul_le_mul_of_nonneg_right hp (by linarith : 0≤q)
  rw [show d+1+b=(d+b)+1 by omega,pow_succ,←mul_assoc]
  push_cast
  linarith
theorem pay_from {q t : ℝ} {d₀ d b : ℕ} (hq : 1≤q) (hd : d₀≤d)
    (h0 : t+d₀≤t*q^(d₀+b)) (hg : 1≤(q-1)*(t+d₀)) :
    t+d≤t*q^(d+b) := by
  induction d,hd using Nat.le_induction with
  | base => exact h0
  | succ n hn ih =>
    apply pay_step hq ih
    have hcast : (d₀:ℝ)≤n := by exact_mod_cast hn
    exact hg.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
theorem pay_large {q : ℝ} (hq : p1≤q) {t r : ℕ}
    (ht : 4≤t ∨ t=2 ∧ 6≤r ∨ t=3 ∧ 3≤r) :
    (t:ℝ)+r≤(t:ℝ)*q^r := by
  have hq1 : 1≤q := by unfold p1 at hq; linarith
  rcases ht with ht|⟨rfl,hr⟩|⟨rfl,hr⟩
  · have htc : (4:ℝ)≤t := by exact_mod_cast ht
    have hb := one_add_mul_sub_le_pow (by linarith : -1≤q) r
    have hh := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) t)
    have h4 : 1≤(t:ℝ)*(q-1) := by
      unfold p1 at hq
      nlinarith [mul_nonneg (sub_nonneg.mpr htc) (by linarith : 0≤q-1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) (Nat.cast_nonneg (α:=ℝ) r)]
  · have hb : (2:ℝ)+6≤2*p1^6 := by norm_num [p1]
    have hg : (1:ℝ)≤(q-1)*(2+6) := by unfold p1 at hq; linarith
    simpa using (pay_from (q:=q) (t:=2) (d₀:=6) (d:=r) (b:=0) hq1 hr
      (hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num [p1]) hq _) (by norm_num))) hg)
  · have hb : (3:ℝ)+3≤3*p1^3 := by norm_num [p1]
    have hg : (1:ℝ)≤(q-1)*(3+3) := by unfold p1 at hq; linarith
    simpa using (pay_from (q:=q) (t:=3) (d₀:=3) (d:=r) (b:=0) hq1 hr
      (hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num [p1]) hq _) (by norm_num))) hg)

theorem pay_nonchain {q : ℝ} (hq : p1≤q) {t r : ℕ}
    (ht : t=2 ∨ t=3) (hr : 2≤r) :
    (t:ℝ)+r≤(t:ℝ)*q^(r+1) := by
  have hq1 : 1≤q := by unfold p1 at hq; linarith
  rcases ht with rfl|rfl
  · have hb : (2:ℝ)+2≤2*p1^3 := by norm_num [p1]
    exact pay_from (q:=q) (t:=2) (d₀:=2) (d:=r) (b:=1) hq1 hr
      (hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num [p1]) hq _) (by norm_num))) (by unfold p1 at hq; norm_num; linarith)
  · have hb : (3:ℝ)+2≤3*p1^3 := by norm_num [p1]
    exact pay_from (q:=q) (t:=3) (d₀:=2) (d:=r) (b:=1) hq1 hr
      (hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num [p1]) hq _) (by norm_num))) (by unfold p1 at hq; norm_num; linarith)
end DS

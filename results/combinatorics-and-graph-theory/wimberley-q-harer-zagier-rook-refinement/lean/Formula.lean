import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace WQ
open Finset
noncomputable section
def qnum (q : ℝ) (n : ℕ) := (1-q^n)/(1-q)
def qfac (q : ℝ) (n : ℕ) := ∏ i ∈ range n, qnum q (i+1)
def T (q : ℝ) (n : ℕ) := ∏ i ∈ range n, (1+q^(i+1))
def evenFac (q : ℝ) (b : ℕ) := ∏ i ∈ range b, qnum q (2*(i+1))
def F (q : ℝ) (a b c : ℕ) := qfac q (a+2*b+c)/(qfac q a*qfac q c*evenFac q b)*
  (T q (a+b+c)*T q b)/(T q (a+b)*T q (b+c))
variable {q : ℝ}
lemma Tp (hq : 0 < q) (n : ℕ) : 0 < T q n := prod_pos fun i _ => by positivity
lemma qp (hq : 0 < q) (hu : q < 1) {n : ℕ} (hn : 0 < n) : 0 < qnum q n :=
  div_pos (sub_pos.mpr (pow_lt_one₀ hq.le hu hn.ne')) (sub_pos.mpr hu)
lemma fp (hq : 0 < q) (hu : q < 1) (n : ℕ) : 0 < qfac q n :=
  prod_pos fun _ _ => qp hq hu (by omega)
lemma fs (q : ℝ) (n : ℕ) : qfac q (n+1) = qfac q n*qnum q (n+1) := prod_range_succ _ _
lemma ts (q : ℝ) (n : ℕ) : T q (n+1) = T q n*(1+q^(n+1)) := prod_range_succ _ _
lemma even_eq (q : ℝ) (n : ℕ) : evenFac q n = qfac q n*T q n := by
  unfold evenFac qfac T
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold qnum
  rw [two_mul,pow_add]
  ring
set_option maxHeartbeats 1500000 in
lemma F_rec (hq : 0 < q) (hu : q < 1) (a b c : ℕ) (hn : 0 < a+2*b+c) :
    F q a b c = (if 0<a then F q (a-1) b c else 0) +
      (if 0<c then q^(2*a+b)*F q a b (c-1) else 0) +
      (if 0<b then q^a*qnum q (a+1)*F q (a+1) (b-1) c else 0) := by
  have P := fp hq hu
  have U := Tp hq
  have eb (i : ℕ) : 0 < evenFac q i := by rw [even_eq]; exact mul_pos (P i) (U i)
  let d := qnum q (a+2*b+c)*(1+q^(a+b+c))
  have hd : 0 < d := mul_pos (qp hq hu hn) (by positivity)
  have A : (if 0<a then F q (a-1) b c else 0)*d =
      F q a b c * (qnum q a*(1+q^(a+b))) := by
    cases a with
    | zero => simp [qnum]
    | succ i =>
      simp only [Nat.succ_pos,if_true,Nat.succ_sub_one]
      have hp := qp hq hu (Nat.succ_pos i)
      have ht := U (b+c)
      unfold F d
      rw [show i+1+2*b+c=i+2*b+c+1 by omega, show i+1+b+c=i+b+c+1 by omega,
        show i+1+b=i+b+1 by omega, fs q (i+2*b+c),fs q i,ts q (i+b+c),ts q (i+b)]
      field_simp
      <;> ring
  have C : (if 0<c then q^(2*a+b)*F q a b (c-1) else 0)*d =
      F q a b c * (q^(2*a+b)*qnum q c*(1+q^(b+c))) := by
    cases c with
    | zero => simp [qnum]
    | succ i =>
      simp only [Nat.succ_pos,if_true,Nat.succ_sub_one]
      have hp := qp hq hu (Nat.succ_pos i)
      unfold F d
      rw [show a+2*b+(i+1)=a+2*b+i+1 by omega,show a+b+(i+1)=a+b+i+1 by omega,
        show b+(i+1)=b+i+1 by omega,fs q (a+2*b+i),fs q i,ts q (a+b+i),ts q (b+i)]
      field_simp
      <;> ring
  have B : (if 0<b then q^a*qnum q (a+1)*F q (a+1) (b-1) c else 0)*d =
      F q a b c * (q^a*qnum q b*(1+q^(b+c))*(1+q^(a+b+c))) := by
    cases b with
    | zero => simp [qnum]
    | succ i =>
      simp only [Nat.succ_pos,if_true,Nat.succ_sub_one]
      have hp := qp hq hu (Nat.succ_pos i)
      have hpa := qp hq hu (Nat.succ_pos a)
      have ht := U (i+c)
      have hti := U i
      have ht' := U (i+1)
      have ht'' := U (a+1+i)
      have hf := P i
      unfold F d
      rw [show a+2*(i+1)+c=a+1+2*i+c+1 by omega,show a+(i+1)=a+1+i by omega,
        show i+1+c=i+c+1 by omega,fs q (a+1+2*i+c),fs q a,ts q (i+c),
        even_eq q i, even_eq q (i+1),fs q i]
      field_simp
      <;> ring
  apply mul_right_cancel₀ hd.ne'
  rw [add_mul,add_mul,A,C,B,← mul_add,← mul_add]
  congr 1
  unfold d qnum
  simp only [two_mul,pow_add]
  ring
end
end WQ

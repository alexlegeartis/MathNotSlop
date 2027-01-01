import Formula
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
namespace WQ
noncomputable def P (q : ℝ) (s b c : ℕ) :=
  q^((b+c)*(s-c)+c.choose 2) * (qfac q s / qfac q (s-c))
lemma P_zero {q : ℝ} (hq : 0 < q) (hu : q < 1) (s : ℕ) :
    P q s 0 0 = 1 := by simp [P,div_self (fp hq hu s).ne']
lemma P_new (q : ℝ) (s a b c : ℕ) (hb : 0 < b) :
    (q^(a+(s-c))*qnum q (a+1))*P q s (b-1) c = P q s b c*(q^a*qnum q (a+1)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  unfold P
  rw [Nat.succ_sub_one,show i+1+c=i+c+1 by omega,add_mul (i+c) 1,one_mul]
  simp only [pow_add]
  ring
lemma P_old {q : ℝ} (hq : 0 < q) (hu : q < 1) (s a b c : ℕ) (hc : 0 < c) (hs : c ≤ s) :
    (q^(2*a+(s-c))*qnum q (s-c+1))*P q s b (c-1) = P q s b c*q^(2*a+b) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  have he : 2*a+(s-(i+1))+((b+i)*(s-i)+i.choose 2) =
      (b+(i+1))*(s-(i+1))+(i+1).choose 2+(2*a+b) := by
    rw [show s-i=s-(i+1)+1 by omega,Nat.choose_succ_succ i 1,Nat.choose_one_right]
    ring
  have hp := qp hq hu (Nat.succ_pos (s-(i+1)))
  have hf := fp hq hu (s-(i+1))
  unfold P
  rw [Nat.succ_sub_one,show qfac q (s-i)=qfac q (s-(i+1))*qnum q (s-(i+1)+1) by
        rw [← fs, show s-(i+1)+1=s-i by omega]]
  have hh := congrArg (fun n : ℕ => q^n) he
  rw [pow_add q (2*a+(s-(i+1))),pow_add q ((b+(i+1))*(s-(i+1))+(i+1).choose 2)] at hh
  have Hden : qnum q (s-(i+1)+1) * (qfac q s / (qfac q (s-(i+1))*qnum q (s-(i+1)+1))) =
      qfac q s / qfac q (s-(i+1)) := by
    field_simp
  calc
    _ = (q^(2*a+(s-(i+1)))*q^((b+i)*(s-i)+i.choose 2)) *
        (qnum q (s-(i+1)+1) * (qfac q s / (qfac q (s-(i+1))*qnum q (s-(i+1)+1)))) := by ring
    _ = _ := by
      rw [hh,Hden]
      ac_rfl
end WQ

import Recurrence
import Prefactor
import Square
namespace WQ
open Finset
noncomputable section
lemma F_zero (q : ℝ) : F q 0 0 0 = 1 := by
  simp [F,qfac,evenFac,T]

lemma W_closed {q : ℝ} (hq : 0<q) (hu : q<1) (s a b c : ℕ) (hcs : c≤s) :
    W q s a b c = P q s b c * F q a b c := by
  by_cases hn : 0<a+2*b+c
  · rw [W_rec hu s a b c hcs hn,F_rec hq hu a b c hn]
    have A :
      (if 0<a then W q s (a-1) b c else 0) =
      P q s b c * (if 0<a then F q (a-1) b c else 0) := by
      by_cases ha : 0<a
      · simp only [ha,if_true]
        exact W_closed hq hu s (a-1) b c hcs
      · simp [ha]
    have C :
      (if 0<c then (q^(2*a+(s-c))*qnum q (s-c+1))*W q s a b (c-1) else 0) =
      P q s b c * (if 0<c then q^(2*a+b)*F q a b (c-1) else 0) := by
      by_cases hc : 0<c
      · simp only [hc,if_true]
        rw [W_closed hq hu s a b (c-1) (by omega),← mul_assoc,P_old hq hu s a b c hc hcs,mul_assoc]
      · simp [hc]
    have B :
      (if 0<b then (q^(a+(s-c))*qnum q (a+1))*W q s (a+1) (b-1) c else 0) =
      P q s b c * (if 0<b then q^a*qnum q (a+1)*F q (a+1) (b-1) c else 0) := by
      by_cases hb : 0<b
      · simp only [hb,if_true]
        rw [W_closed hq hu s (a+1) (b-1) c hcs,← mul_assoc,P_new q s a b c hb,mul_assoc]
      · simp [hb]
    rw [A,C,B,mul_add,mul_add]
  · have a0 : a=0 := by omega
    have b0 : b=0 := by omega
    have c0 : c=0 := by omega
    subst a; subst b; subst c
    rw [W_zero,P_zero hq hu,F_zero,mul_one]
termination_by a+2*b+c
decreasing_by all_goals omega

def Wsquare (q : ℝ) (s n k : ℕ) : ℝ :=
  ∑ p ∈ placements s n (n-k) k, wt q p

lemma W_square {q : ℝ} (hq : 0<q) (hu : q<1) (s n k : ℕ) (hk : k≤n) (hs : k≤s) :
    Wsquare q s n k =
      q^(n*(s-k)+k.choose 2) * oddFac q n *
      (qfac q s/(qfac q k*qfac q (s-k))) *
      (qfac q n/(qfac q k*qfac q (n-k))) *
      ∏ i ∈ range k, (1+q^(n+i+1)) := by
  have H := W_closed hq hu s k (n-k) k hs
  rw [square hq hu n k hk] at H
  unfold W at H
  rw [Nat.add_sub_of_le hk] at H
  rw [Wsquare,H]
  unfold P
  rw [Nat.sub_add_cancel hk]
  ring
end
end WQ

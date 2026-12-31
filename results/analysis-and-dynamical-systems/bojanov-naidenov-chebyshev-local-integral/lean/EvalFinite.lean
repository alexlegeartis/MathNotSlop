import Polys
import CosBounds
import Mathlib.Algebra.Polynomial.Roots
namespace BN
open Polynomial Finset
open scoped BigOperators
set_option maxHeartbeats 0

theorem T_eval_rec (n : Nat) (x : ℝ) :
    (T (n+2)).eval x=2*x*(T (n+1)).eval x-(T n).eval x := by
  simp [T]

theorem T_eval_0 (x : ℝ) : (T 0).eval x = (1 : ℝ)*x^0 := by
  simp [T]

theorem T_eval_1 (x : ℝ) : (T 1).eval x = (1 : ℝ)*x^1 := by
  simp [T]

theorem T_eval_2 (x : ℝ) : (T 2).eval x = (2 : ℝ)*x^2 + (-1 : ℝ)*x^0 := by
  have H := T_eval_rec 0 x
  norm_num only [Nat.reduceAdd] at H
  rw [H,T_eval_0,T_eval_1]
  ring

theorem T_eval_3 (x : ℝ) : (T 3).eval x = (4 : ℝ)*x^3 + (-3 : ℝ)*x^1 := by
  have H := T_eval_rec 1 x
  norm_num only [Nat.reduceAdd] at H
  rw [H,T_eval_1,T_eval_2]
  ring

theorem T_eval_4 (x : ℝ) : (T 4).eval x = (8 : ℝ)*x^4 + (-8 : ℝ)*x^2 + (1 : ℝ)*x^0 := by
  have H := T_eval_rec 2 x
  norm_num only [Nat.reduceAdd] at H
  rw [H,T_eval_2,T_eval_3]
  ring

theorem T_eval_5 (x : ℝ) : (T 5).eval x = (16 : ℝ)*x^5 + (-20 : ℝ)*x^3 + (5 : ℝ)*x^1 := by
  have H := T_eval_rec 3 x
  norm_num only [Nat.reduceAdd] at H
  rw [H,T_eval_3,T_eval_4]
  ring

theorem T_eval_6 (x : ℝ) : (T 6).eval x = (32 : ℝ)*x^6 + (-48 : ℝ)*x^4 + (18 : ℝ)*x^2 + (-1 : ℝ)*x^0 := by
  have H := T_eval_rec 4 x
  norm_num only [Nat.reduceAdd] at H
  rw [H,T_eval_4,T_eval_5]
  ring

theorem T_eval_7 (x : ℝ) : (T 7).eval x = (64 : ℝ)*x^7 + (-112 : ℝ)*x^5 + (56 : ℝ)*x^3 + (-7 : ℝ)*x^1 := by
  have H := T_eval_rec 5 x
  norm_num only [Nat.reduceAdd] at H
  rw [H,T_eval_5,T_eval_6]
  ring

theorem T_eval_8 (x : ℝ) : (T 8).eval x = (128 : ℝ)*x^8 + (-256 : ℝ)*x^6 + (160 : ℝ)*x^4 + (-32 : ℝ)*x^2 + (1 : ℝ)*x^0 := by
  have H := T_eval_rec 6 x
  norm_num only [Nat.reduceAdd] at H
  rw [H,T_eval_6,T_eval_7]
  ring

theorem T_eval_9 (x : ℝ) : (T 9).eval x = (256 : ℝ)*x^9 + (-576 : ℝ)*x^7 + (432 : ℝ)*x^5 + (-120 : ℝ)*x^3 + (9 : ℝ)*x^1 := by
  have H := T_eval_rec 7 x
  norm_num only [Nat.reduceAdd] at H
  rw [H,T_eval_7,T_eval_8]
  ring

theorem T_eval_10 (x : ℝ) : (T 10).eval x = (512 : ℝ)*x^10 + (-1280 : ℝ)*x^8 + (1120 : ℝ)*x^6 + (-400 : ℝ)*x^4 + (50 : ℝ)*x^2 + (-1 : ℝ)*x^0 := by
  have H := T_eval_rec 8 x
  norm_num only [Nat.reduceAdd] at H
  rw [H,T_eval_8,T_eval_9]
  ring

theorem T_eval_11 (x : ℝ) : (T 11).eval x = (1024 : ℝ)*x^11 + (-2816 : ℝ)*x^9 + (2816 : ℝ)*x^7 + (-1232 : ℝ)*x^5 + (220 : ℝ)*x^3 + (-11 : ℝ)*x^1 := by
  have H := T_eval_rec 9 x
  norm_num only [Nat.reduceAdd] at H
  rw [H,T_eval_9,T_eval_10]
  ring

noncomputable def P11 : Polynomial ℝ := P 11 (6/11)

noncomputable def P11_explicit : Polynomial ℝ := C (500136582840559753791657984/895432480824202690787843 : ℝ)*X^11 + C (322060627850283554552573440/895432480824202690787843 : ℝ)*X^10 + C (-1463211446569755415763890176/895432480824202690787843 : ℝ)*X^9 + C (-781195306360704573690922240/895432480824202690787843 : ℝ)*X^8 + C (1566471777869157758864512896/895432480824202690787843 : ℝ)*X^7 + C (658378094133385120154575520/895432480824202690787843 : ℝ)*X^6 + C (-739001551887583320479480832/895432480824202690787843 : ℝ)*X^5 + C (-224205466153334719209503600/895432480824202690787843 : ℝ)*X^4 + C (143478345400547291812776120/895432480824202690787843 : ℝ)*X^3 + C (26342267184022707371672350/895432480824202690787843 : ℝ)*X^2 + C (-7873706863195845171973176/895432480824202690787843 : ℝ)*X^1 + C (-484787858235594071087435/895432480824202690787843 : ℝ)*X^0

theorem P11_eval (x : ℝ) : P11.eval x = (500136582840559753791657984/895432480824202690787843 : ℝ)*x^11 + (322060627850283554552573440/895432480824202690787843 : ℝ)*x^10 + (-1463211446569755415763890176/895432480824202690787843 : ℝ)*x^9 + (-781195306360704573690922240/895432480824202690787843 : ℝ)*x^8 + (1566471777869157758864512896/895432480824202690787843 : ℝ)*x^7 + (658378094133385120154575520/895432480824202690787843 : ℝ)*x^6 + (-739001551887583320479480832/895432480824202690787843 : ℝ)*x^5 + (-224205466153334719209503600/895432480824202690787843 : ℝ)*x^4 + (143478345400547291812776120/895432480824202690787843 : ℝ)*x^3 + (26342267184022707371672350/895432480824202690787843 : ℝ)*x^2 + (-7873706863195845171973176/895432480824202690787843 : ℝ)*x^1 + (-484787858235594071087435/895432480824202690787843 : ℝ)*x^0 := by
  rw [P11,P_eval]
  norm_num [err,absIndex,Finset.sum_range_succ,T_eval_0,T_eval_1,T_eval_2,T_eval_3,T_eval_4,T_eval_5,T_eval_6,T_eval_7,T_eval_8,T_eval_9,T_eval_10,T_eval_11] <;> ring

theorem P11_eq_explicit : P11=P11_explicit := by
  apply Polynomial.funext
  intro x
  rw [P11_eval]
  simp [P11_explicit]

noncomputable def D11 (x : ℝ) : ℝ := (5501502411246157291708237824/895432480824202690787843 : ℝ)*x^10 + (3220606278502835545525734400/895432480824202690787843 : ℝ)*x^9 + (-13168903019127798741875011584/895432480824202690787843 : ℝ)*x^8 + (-6249562450885636589527377920/895432480824202690787843 : ℝ)*x^7 + (10965302445084104312051590272/895432480824202690787843 : ℝ)*x^6 + (3950268564800310720927453120/895432480824202690787843 : ℝ)*x^5 + (-3695007759437916602397404160/895432480824202690787843 : ℝ)*x^4 + (-896821864613338876838014400/895432480824202690787843 : ℝ)*x^3 + (430435036201641875438328360/895432480824202690787843 : ℝ)*x^2 + (52684534368045414743344700/895432480824202690787843 : ℝ)*x^1 + (-7873706863195845171973176/895432480824202690787843 : ℝ)*x^0

noncomputable def D211 (x : ℝ) : ℝ := (55015024112461572917082378240/895432480824202690787843 : ℝ)*x^9 + (28985456506525519909731609600/895432480824202690787843 : ℝ)*x^8 + (-105351224153022389935000092672/895432480824202690787843 : ℝ)*x^7 + (-43746937156199456126691645440/895432480824202690787843 : ℝ)*x^6 + (65791814670504625872309541632/895432480824202690787843 : ℝ)*x^5 + (19751342824001553604637265600/895432480824202690787843 : ℝ)*x^4 + (-14780031037751666409589616640/895432480824202690787843 : ℝ)*x^3 + (-2690465593840016630514043200/895432480824202690787843 : ℝ)*x^2 + (860870072403283750876656720/895432480824202690787843 : ℝ)*x^1 + (52684534368045414743344700/895432480824202690787843 : ℝ)*x^0

theorem P11_deriv (x : ℝ) :
    P11.derivative.eval x=D11 x := by
  rw [P11_eq_explicit]
  simp [P11_explicit,D11,Polynomial.derivative_add,Polynomial.derivative_mul,
    Polynomial.derivative_pow,Polynomial.derivative_C,Polynomial.derivative_X]
  ring

theorem P11_deriv2 (x : ℝ) :
    P11.derivative.derivative.eval x=D211 x := by
  rw [P11_eq_explicit]
  simp [P11_explicit,D211,Polynomial.derivative_add,Polynomial.derivative_mul,
    Polynomial.derivative_pow,Polynomial.derivative_C,Polynomial.derivative_X]
  ring

theorem P11_deriv_x0 : (169228/10000 : ℝ) < P11.derivative.eval x0 := by
  rw [P11_deriv]
  norm_num [D11,x0]

theorem term_abs_bound (c x : ℝ) (k : Nat) (hx : |x|≤1) :
    |c*x^k|≤|c| := by
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

theorem P11_deriv2_bound (x : ℝ) (hx : |x|≤1) :
    |P11.derivative.derivative.eval x|≤(376384:ℝ) := by
  rw [P11_deriv2]
  unfold D211
  apply abs_le.mpr
  have hAbs0 := term_abs_bound (55015024112461572917082378240/895432480824202690787843 : ℝ) x 9 hx
  have hAbsC0 : |(55015024112461572917082378240/895432480824202690787843 : ℝ)|=(55015024112461572917082378240/895432480824202690787843 : ℝ) := by norm_num
  rw [hAbsC0] at hAbs0
  obtain ⟨hl0,hr0⟩ := abs_le.mp hAbs0
  have hAbs1 := term_abs_bound (28985456506525519909731609600/895432480824202690787843 : ℝ) x 8 hx
  have hAbsC1 : |(28985456506525519909731609600/895432480824202690787843 : ℝ)|=(28985456506525519909731609600/895432480824202690787843 : ℝ) := by norm_num
  rw [hAbsC1] at hAbs1
  obtain ⟨hl1,hr1⟩ := abs_le.mp hAbs1
  have hAbs2 := term_abs_bound (-105351224153022389935000092672/895432480824202690787843 : ℝ) x 7 hx
  have hAbsC2 : |(-105351224153022389935000092672/895432480824202690787843 : ℝ)|=(105351224153022389935000092672/895432480824202690787843 : ℝ) := by norm_num
  rw [hAbsC2] at hAbs2
  obtain ⟨hl2,hr2⟩ := abs_le.mp hAbs2
  have hAbs3 := term_abs_bound (-43746937156199456126691645440/895432480824202690787843 : ℝ) x 6 hx
  have hAbsC3 : |(-43746937156199456126691645440/895432480824202690787843 : ℝ)|=(43746937156199456126691645440/895432480824202690787843 : ℝ) := by norm_num
  rw [hAbsC3] at hAbs3
  obtain ⟨hl3,hr3⟩ := abs_le.mp hAbs3
  have hAbs4 := term_abs_bound (65791814670504625872309541632/895432480824202690787843 : ℝ) x 5 hx
  have hAbsC4 : |(65791814670504625872309541632/895432480824202690787843 : ℝ)|=(65791814670504625872309541632/895432480824202690787843 : ℝ) := by norm_num
  rw [hAbsC4] at hAbs4
  obtain ⟨hl4,hr4⟩ := abs_le.mp hAbs4
  have hAbs5 := term_abs_bound (19751342824001553604637265600/895432480824202690787843 : ℝ) x 4 hx
  have hAbsC5 : |(19751342824001553604637265600/895432480824202690787843 : ℝ)|=(19751342824001553604637265600/895432480824202690787843 : ℝ) := by norm_num
  rw [hAbsC5] at hAbs5
  obtain ⟨hl5,hr5⟩ := abs_le.mp hAbs5
  have hAbs6 := term_abs_bound (-14780031037751666409589616640/895432480824202690787843 : ℝ) x 3 hx
  have hAbsC6 : |(-14780031037751666409589616640/895432480824202690787843 : ℝ)|=(14780031037751666409589616640/895432480824202690787843 : ℝ) := by norm_num
  rw [hAbsC6] at hAbs6
  obtain ⟨hl6,hr6⟩ := abs_le.mp hAbs6
  have hAbs7 := term_abs_bound (-2690465593840016630514043200/895432480824202690787843 : ℝ) x 2 hx
  have hAbsC7 : |(-2690465593840016630514043200/895432480824202690787843 : ℝ)|=(2690465593840016630514043200/895432480824202690787843 : ℝ) := by norm_num
  rw [hAbsC7] at hAbs7
  obtain ⟨hl7,hr7⟩ := abs_le.mp hAbs7
  have hAbs8 := term_abs_bound (860870072403283750876656720/895432480824202690787843 : ℝ) x 1 hx
  have hAbsC8 : |(860870072403283750876656720/895432480824202690787843 : ℝ)|=(860870072403283750876656720/895432480824202690787843 : ℝ) := by norm_num
  rw [hAbsC8] at hAbs8
  obtain ⟨hl8,hr8⟩ := abs_le.mp hAbs8
  have hAbs9 := term_abs_bound (52684534368045414743344700/895432480824202690787843 : ℝ) x 0 hx
  have hAbsC9 : |(52684534368045414743344700/895432480824202690787843 : ℝ)|=(52684534368045414743344700/895432480824202690787843 : ℝ) := by norm_num
  rw [hAbsC9] at hAbs9
  obtain ⟨hl9,hr9⟩ := abs_le.mp hAbs9
  constructor <;> linarith

#print axioms P11_eq_explicit
#print axioms P11_deriv_x0
#print axioms P11_deriv2_bound
end BN

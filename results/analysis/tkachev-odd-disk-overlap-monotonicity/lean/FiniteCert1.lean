import PolyBase
open Finset
namespace Tk
noncomputable section
lemma low1 (t : ℝ) (ht : 0≤t) (ht1 : t≤1) : 0<F 1 1 ((499999999/10^9:ℝ)*t) := by
  have E : F 1 1 ((499999999/10^9:ℝ)*t) = ((1:ℝ)/1000000000000)+((999999999999:ℝ)/1000000000000)*t^0*(1-t)^1+((1999:ℝ)/1000000000000)*t^1*(1-t)^0 := by
    rw [F_eval]
    norm_num [coeffR,coeffQ,Finset.sum_range_succ]
    ring
  rw [E]
  have hn : 0≤1-t := sub_nonneg.mpr ht1
  positivity
lemma up1 : F 1 1 (500000001/10^9:ℝ)<0 := by
  rw [F_eval]
  norm_num [coeffR,coeffQ,Finset.sum_range_succ]
lemma low2 (t : ℝ) (ht : 0≤t) (ht1 : t≤1) : 0<F 2 1 ((276393202/10^9:ℝ)*t) := by
  have E : F 2 1 ((276393202/10^9:ℝ)*t) = ((1:ℝ)/1000000000000)+((999999999999:ℝ)/1000000000000)*t^0*(1-t)^2+((309016994999:ℝ)/500000000000)*t^1*(1-t)^1+((27903201:ℝ)/50000000000000000)*t^2*(1-t)^0 := by
    rw [F_eval]
    norm_num [coeffR,coeffQ,Finset.sum_range_succ]
    ring
  rw [E]
  have hn : 0≤1-t := sub_nonneg.mpr ht1
  positivity
lemma up2 : F 2 1 (276393203/10^9:ℝ)<0 := by
  rw [F_eval]
  norm_num [coeffR,coeffQ,Finset.sum_range_succ]
lemma low3 (t : ℝ) (ht : 0≤t) (ht1 : t≤1) : 0<F 3 1 ((172673164/10^9:ℝ)*t) := by
  have E : F 3 1 ((172673164/10^9:ℝ)*t) = ((1:ℝ)/1000000000000)+((999999999999:ℝ)/1000000000000)*t^0*(1-t)^3+((1445941523997:ℝ)/1000000000000)*t^1*(1-t)^2+((32376218804886801:ℝ)/62500000000000000)*t^2*(1-t)^1+((15133080390936803:ℝ)/7812500000000000000000000)*t^3*(1-t)^0 := by
    rw [F_eval]
    norm_num [coeffR,coeffQ,Finset.sum_range_succ]
    ring
  rw [E]
  have hn : 0≤1-t := sub_nonneg.mpr ht1
  positivity
lemma up3 : F 3 1 (172673165/10^9:ℝ)<0 := by
  rw [F_eval]
  norm_num [coeffR,coeffQ,Finset.sum_range_succ]
lemma low4 (t : ℝ) (ht : 0≤t) (ht1 : t≤1) : 0<F 4 1 ((117472338/10^9:ℝ)*t) := by
  have E : F 4 1 ((117472338/10^9:ℝ)*t) = ((1:ℝ)/1000000000000)+((999999999999:ℝ)/1000000000000)*t^0*(1-t)^4+((588846816999:ℝ)/250000000000)*t^1*(1-t)^3+((57467119216388427:ℝ)/31250000000000000)*t^2*(1-t)^2+((14861323645010082376189011:ℝ)/31250000000000000000000000)*t^3*(1-t)^1+((4430430274119577673961141:ℝ)/31250000000000000000000000000000000)*t^4*(1-t)^0 := by
    rw [F_eval]
    norm_num [coeffR,coeffQ,Finset.sum_range_succ]
    ring
  rw [E]
  have hn : 0≤1-t := sub_nonneg.mpr ht1
  positivity
lemma up4 : F 4 1 (117472339/10^9:ℝ)<0 := by
  rw [F_eval]
  norm_num [coeffR,coeffQ,Finset.sum_range_succ]
lemma low5 (t : ℝ) (ht : 0≤t) (ht1 : t≤1) : 0<F 5 1 ((84888051/10^9:ℝ)*t) := by
  have E : F 5 1 ((84888051/10^9:ℝ)*t) = ((1:ℝ)/1000000000000)+((999999999999:ℝ)/1000000000000)*t^0*(1-t)^5+((660447795999:ℝ)/200000000000)*t^1*(1-t)^4+((101841841607485803:ℝ)/25000000000000000)*t^2*(1-t)^3+((22240766029694362760410047:ℝ)/10000000000000000000000000)*t^3*(1-t)^2+((45322376750590851850088242242867633:ℝ)/100000000000000000000000000000000000)*t^4*(1-t)^1+((1148607709712770036558124120483646717:ℝ)/250000000000000000000000000000000000000000000)*t^5*(1-t)^0 := by
    rw [F_eval]
    norm_num [coeffR,coeffQ,Finset.sum_range_succ]
    ring
  rw [E]
  have hn : 0≤1-t := sub_nonneg.mpr ht1
  positivity
lemma up5 : F 5 1 (84888052/10^9:ℝ)<0 := by
  rw [F_eval]
  norm_num [coeffR,coeffQ,Finset.sum_range_succ]
end
end Tk

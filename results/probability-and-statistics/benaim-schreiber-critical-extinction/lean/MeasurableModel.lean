import Pullback
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]
def BorelMat (A : Ω→Vec ι→Mat ι) : Prop :=
  Measurable fun p : Ω×Vec ι => A p.1 p.2
theorem pop_measurable (A : Ω→Vec ι→Mat ι) (hA : BorelMat A) :
    Measurable (fun p : Ω×Vec ι =>pop A p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  exact Finset.measurable_sum _ (fun j _=>(mat_entry_measurable _ hA i j).mul ((measurable_pi_apply j).comp measurable_snd))
theorem traj_measurable (T : Ω→Ω) (hT : Measurable T) (A : Ω→Vec ι→Mat ι) (hA : BorelMat A) (n : ℕ) :
    Measurable (fun p : Ω×Vec ι=>traj T A n p.1 p.2) := by
  induction n with
  | zero=>exact measurable_snd
  | succ n ih=>exact ih.comp ((hT.comp measurable_fst).prodMk (pop_measurable A hA))
theorem pull_measurable (T : Ω ≃ᵐ Ω) (A : Ω→Vec ι→Mat ι) (hA : BorelMat A) (x : Vec ι) (n : ℕ) :
    Measurable (pull T A x n) :=
  (traj_measurable T T.measurable A hA n).comp ((T.symm.measurable.iterate n).prodMk measurable_const)
theorem forward_measurable (T : Ω ≃ᵐ Ω) (A : Ω→Vec ι→Mat ι) (hA : BorelMat A) (x : Vec ι) (n : ℕ) :
    Measurable (fun ω=>traj T A n ω x) :=
  (traj_measurable T T.measurable A hA n).comp (measurable_id.prodMk measurable_const)
theorem lin_measurable (T : Ω→Ω) (hT : Measurable T) (B : Ω→Mat ι) (hB : Measurable B) (n : ℕ) :
    Measurable (linProd T B n) := by
  induction n with
  | zero=>exact measurable_const
  | succ n ih=>
    apply measurable_pi_lambda; intro i
    apply measurable_pi_lambda; intro j
    exact Finset.measurable_sum _ (fun k _=>((mat_entry_measurable _ ih i k).comp hT).mul (mat_entry_measurable B hB k j))
theorem zero_linear_measurable (A : Ω→Vec ι→Mat ι) (hA : BorelMat A) :
    Measurable (fun ω=>A ω 0) := hA.comp (measurable_id.prodMk measurable_const)
theorem dot_measurable (w y : Ω→Vec ι) (hw : Measurable w) (hy : Measurable y) :
    Measurable (fun ω=>dot (w ω) (y ω)) :=
  Finset.measurable_sum _ fun i _=>((measurable_pi_apply i).comp hw).mul ((measurable_pi_apply i).comp hy)
def maxM (T : Ω ≃ᵐ Ω) (A : Ω→Vec ι→Mat ι) (x : Vec ι) (w : Ω→Vec ι) (ω : Ω) : ℝ :=
  Mval (fun n=>pull T A x n ω) (w ω)
theorem maxM_measurable (T : Ω ≃ᵐ Ω) (A : Ω→Vec ι→Mat ι) (hA : BorelMat A)
    (x : Vec ι) (w : Ω→Vec ι) (hw : Measurable w) :
    Measurable (maxM T A x w) := by
  exact Measurable.limsup (fun n=>dot_measurable w (pull T A x n) hw (pull_measurable T A hA x n))
end
end BS

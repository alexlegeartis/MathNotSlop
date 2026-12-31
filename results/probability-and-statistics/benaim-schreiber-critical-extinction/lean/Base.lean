import Mathlib.Analysis.Matrix.Normed
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
abbrev Vec (ι : Type*) := ι → ℝ
abbrev Mat (ι : Type*) := Matrix ι ι ℝ
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
def NN (x : Vec ι) : Prop := ∀ i, 0≤x i
def PP (x : Vec ι) : Prop := ∀ i, 0<x i
def MNN (B : Mat ι) : Prop := ∀ i j, 0≤B i j
def MPP (B : Mat ι) : Prop := ∀ i j, 0<B i j
def noZeroRows (B : Mat ι) : Prop := ∀ i,∃ j,0<B i j
def noZeroCols (B : Mat ι) : Prop := ∀ j,∃ i,0<B i j
def simplex (x : Vec ι) : Prop := NN x ∧ ∑ i,x i=1
def dot (w x : Vec ι) : ℝ := ∑ i,w i*x i
theorem nn_zero : NN (0:Vec ι) := fun _=>by simp
theorem pp_nn {x : Vec ι} (h : PP x) : NN x := fun i=>(h i).le
theorem vec_pos_at {x : Vec ι} (hx : NN x) (hne : x≠0) : ∃i,0<x i := by
  by_contra! h
  apply hne
  funext i
  exact le_antisymm (h i) (hx i)
theorem mulVec_nn {B : Mat ι} {x : Vec ι} (hB : MNN B) (hx : NN x) :
    NN (B *ᵥ x) := fun i=>sum_nonneg fun j _=>mul_nonneg (hB i j) (hx j)
theorem mulVec_pp {B : Mat ι} {x : Vec ι} (hB : MPP B) (hx : NN x) (hne : x≠0) :
    PP (B *ᵥ x) := by
  obtain ⟨j,hj⟩ := vec_pos_at hx hne
  intro i
  change 0<∑ k,B i k*x k
  exact sum_pos' (fun k _=>mul_nonneg (hB i k).le (hx k))
    ⟨j,mem_univ _,mul_pos (hB i j) hj⟩
theorem dot_nn {w x : Vec ι} (hw : NN w) (hx : NN x) : 0≤dot w x :=
  sum_nonneg fun i _=>mul_nonneg (hw i) (hx i)
theorem dot_positive {w x : Vec ι} (hw : PP w) (hx : NN x) (hne : x≠0) : 0<dot w x := by
  obtain ⟨i,hi⟩ := vec_pos_at hx hne
  exact sum_pos' (fun i _=>mul_nonneg (hw i).le (hx i)) ⟨i,mem_univ _,mul_pos (hw i) hi⟩
theorem dot_mulVec (w x : Vec ι) (B : Mat ι) :
    dot w (B *ᵥ x)=dot (B.transpose *ᵥ w) x := by
  change w ⬝ᵥ (B *ᵥ x)=(B.transpose *ᵥ w) ⬝ᵥ x
  rw [Matrix.dotProduct_mulVec,Matrix.mulVec_transpose]
theorem dot_smul (c : ℝ) (w x : Vec ι) : dot (c • w) x=c*dot w x := by
  unfold dot
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  simp [mul_assoc]
/-- Exact forward nonlinear cocycle with the source population update. -/
def pop (A : Ω → Vec ι → Mat ι) (ω : Ω) (x : Vec ι) : Vec ι := A ω x *ᵥ x
def traj (T : Ω → Ω) (A : Ω → Vec ι → Mat ι) : ℕ → Ω → Vec ι → Vec ι
  | 0,_,x => x
  | n+1,ω,x => traj T A n (T ω) (pop A ω x)
def nonlinearProd (T : Ω → Ω) (A : Ω → Vec ι → Mat ι) : ℕ → Ω → Vec ι → Mat ι
  | 0,_,_ => 1
  | n+1,ω,x => nonlinearProd T A n (T ω) (pop A ω x) * A ω x
def linProd (T : Ω → Ω) (B : Ω → Mat ι) : ℕ → Ω → Mat ι
  | 0,_ => 1
  | n+1,ω => linProd T B n (T ω) * B ω
theorem traj_prod (T : Ω → Ω) (A : Ω → Vec ι → Mat ι) (n : ℕ) (ω : Ω) (x : Vec ι) :
    traj T A n ω x=nonlinearProd T A n ω x *ᵥ x := by
  induction n generalizing ω x with
  | zero=>simp [traj,nonlinearProd]
  | succ n ih =>
    rw [traj,nonlinearProd,← Matrix.mulVec_mulVec,← pop,ih]
theorem pop_zero (A : Ω → Vec ι → Mat ι) (ω : Ω) : pop A ω 0=0 := by simp [pop]
theorem traj_zero (T : Ω → Ω) (A : Ω → Vec ι → Mat ι) (n : ℕ) (ω : Ω) :
    traj T A n ω 0=0 := by
  induction n generalizing ω with
  | zero=>rfl
  | succ n ih=>rw [traj,pop_zero,ih]
theorem nonlinear_zero (T : Ω → Ω) (A : Ω → Vec ι → Mat ι) (n : ℕ) (ω : Ω) :
    nonlinearProd T A n ω 0=linProd T (fun ω=>A ω 0) n ω := by
  induction n generalizing ω with
  | zero=>rfl
  | succ n ih=>rw [nonlinearProd,linProd,pop_zero,ih]
theorem traj_nn (T : Ω → Ω) (A : Ω → Vec ι → Mat ι)
    (hA : ∀ω x,NN x→MNN (A ω x)) (n : ℕ) (ω : Ω) (x : Vec ι) (hx : NN x) :
    NN (traj T A n ω x) := by
  induction n generalizing ω x with
  | zero=>exact hx
  | succ n ih=>exact ih (T ω) (pop A ω x) (mulVec_nn (hA ω x hx) hx)
theorem traj_tail (T : Ω → Ω) (A : Ω → Vec ι → Mat ι) (n : ℕ) (ω : Ω) (x : Vec ι) :
    traj T A (n+1) ω x=pop A (T^[n] ω) (traj T A n ω x) := by
  induction n generalizing ω x with
  | zero=>rfl
  | succ n ih =>
    rw [traj,ih,Function.iterate_succ_apply,← traj]
theorem lin_tail (T : Ω → Ω) (B : Ω → Mat ι) (n : ℕ) (ω : Ω) :
    linProd T B (n+1) ω=B (T^[n] ω)*linProd T B n ω := by
  induction n generalizing ω with
  | zero=>simp [linProd]
  | succ n ih =>
    rw [linProd,ih,Function.iterate_succ_apply,mul_assoc,← linProd]
theorem lin_nn (T : Ω → Ω) (B : Ω → Mat ι) (hB : ∀ω,MNN (B ω)) (n : ℕ) (ω : Ω) :
    MNN (linProd T B n ω) := by
  induction n generalizing ω with
  | zero=>intro i j; simp [linProd,Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    intro i j
    rw [linProd,Matrix.mul_apply]
    exact sum_nonneg fun k _=>mul_nonneg (ih (T ω) i k) (hB ω k j)
theorem lin_apply (T : Ω → Ω) (B : Ω → Mat ι) (n : ℕ) (ω : Ω) (x : Vec ι) :
    linProd T B n ω *ᵥ x=traj T (fun ω _=>B ω) n ω x := by
  induction n generalizing ω x with
  | zero=>simp [linProd,traj]
  | succ n ih=>rw [linProd,← Matrix.mulVec_mulVec,ih,traj,pop]
variable [MeasurableSpace Ω]
def pull (T : Ω ≃ᵐ Ω) (A : Ω → Vec ι → Mat ι) (x : Vec ι) (n : ℕ) (ω : Ω) : Vec ι :=
  traj T A n (T.symm^[n] ω) x
theorem inverse_iterate (T : Ω ≃ᵐ Ω) (n : ℕ) (ω : Ω) :
    T^[n] (T.symm^[n] ω)=ω := by
  induction n generalizing ω with
  | zero=>rfl
  | succ n ih=>rw [Function.iterate_succ_apply,Function.iterate_succ_apply',MeasurableEquiv.apply_symm_apply,ih]
theorem inverse_iterate' (T : Ω ≃ᵐ Ω) (n : ℕ) (ω : Ω) :
    T.symm^[n] (T^[n] ω)=ω := inverse_iterate T.symm n ω
theorem pull_succ_shift (T : Ω ≃ᵐ Ω) (A : Ω → Vec ι → Mat ι) (x : Vec ι) (n : ℕ) (ω : Ω) :
    pull T A x (n+1) (T ω)=pop A ω (pull T A x n ω) := by
  unfold pull
  rw [Function.iterate_succ_apply,MeasurableEquiv.symm_apply_apply,traj_tail,inverse_iterate]
theorem pull_forward (T : Ω ≃ᵐ Ω) (A : Ω → Vec ι → Mat ι) (x : Vec ι) (n : ℕ) (ω : Ω) :
    pull T A x n (T^[n] ω)=traj T A n ω x := by
  unfold pull
  rw [inverse_iterate']
theorem ae_iterates {μ : Measure Ω} (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    {p : Ω→Prop} (h : ∀ᵐ ω ∂μ,p ω) : ∀ᵐ ω ∂μ,∀ n : ℕ,p (T^[n] ω) := by
  rw [ae_all_iff]
  intro n
  exact (hT.iterate n).quasiMeasurePreserving.ae h
/-- A3 exactly on all nonnegative initial vectors and all lengths ≥ N on
a full-probability set, not just linearization or iid environments. -/
def A3 (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (A : Ω → Vec ι → Mat ι) : Prop :=
  ∃ N : ℕ, 0<N ∧ ∀ᵐ ω ∂μ,∀ n≥N,∀ x,NN x → MPP (nonlinearProd T A n ω x)
theorem A3_linear (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (A : Ω → Vec ι → Mat ι) (h : A3 μ T A) :
    ∃ N : ℕ,0<N ∧ ∀ᵐ ω ∂μ,∀ n≥N,MPP (linProd T (fun ω=>A ω 0) n ω) := by
  obtain ⟨N,hN,h⟩ := h
  refine ⟨N,hN,?_⟩
  filter_upwards [h] with ω hω
  intro n hn
  rw [← nonlinear_zero T A]
  exact hω n hn 0 nn_zero
end
end BS

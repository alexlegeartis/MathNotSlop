import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace HardyDev
noncomputable section
open Set
open scoped BigOperators

structure Generator where
  f : ℝ → ℝ
  cont : ContinuousOn f (Ioi 0)
  inc : StrictMonoOn f (Ioi 0)
  zero : f 1 = 0

def Positive {n:ℕ}(x:Fin (n+1)→ℝ):Prop:=∀i,0<x i

def F (g:Generator){n:ℕ}(x:Fin (n+1)→ℝ)(y:ℝ):ℝ:=∑i,g.f (x i/y)

lemma f_nonneg (g:Generator){t:ℝ}(h:1≤t):0≤g.f t:=by
  rw [←g.zero]
  exact g.inc.monotoneOn (by norm_num) (by exact lt_of_lt_of_le zero_lt_one h) h

lemma f_nonpos (g:Generator){t:ℝ}(h:0<t)(h1:t≤1):g.f t≤0:=by
  rw [←g.zero]
  exact g.inc.monotoneOn h (by norm_num) h1

lemma f_neg (g:Generator){t:ℝ}(h:0<t)(h1:t<1):g.f t<0:=by
  rw [←g.zero]
  exact g.inc h (by norm_num) h1

lemma F_cont (g:Generator){n:ℕ}(x:Fin (n+1)→ℝ)(hx:Positive x):
    ContinuousOn (F g x) (Ioi 0):=by
  unfold F
  apply continuousOn_finsetSum
  intro i hi
  refine g.cont.comp (continuousOn_const.div continuousOn_id (fun y hy=>ne_of_gt hy)) ?_
  intro y hy
  exact div_pos (hx i) hy

lemma F_strictAnti (g:Generator){n:ℕ}(x:Fin (n+1)→ℝ)(hx:Positive x):
    StrictAntiOn (F g x) (Ioi 0):=by
  intro y hy z hz h
  unfold F
  apply Finset.sum_lt_sum
  · intro i hi
    exact (g.inc (div_pos (hx i) hz) (div_pos (hx i) hy)
      (div_lt_div_of_pos_left (hx i) hy h)).le
  · refine ⟨0,Finset.mem_univ _,?_⟩
    exact g.inc (div_pos (hx 0) hz) (div_pos (hx 0) hy)
      (div_lt_div_of_pos_left (hx 0) hy h)

lemma F_nonneg_at (g:Generator){n:ℕ}(x:Fin (n+1)→ℝ)(hx:Positive x)
    {y:ℝ}(hy:0<y)(H:∀i,y≤x i):0≤F g x y:=by
  unfold F
  exact Finset.sum_nonneg fun i hi=>f_nonneg g ((le_div_iff₀ hy).mpr (by simpa using H i))

lemma F_nonpos_at (g:Generator){n:ℕ}(x:Fin (n+1)→ℝ)(hx:Positive x)
    {y:ℝ}(hy:0<y)(H:∀i,x i≤y):F g x y≤0:=by
  unfold F
  exact Finset.sum_nonpos fun i hi=>f_nonpos g (div_pos (hx i) hy)
    ((div_le_iff₀ hy).mpr (by simpa using H i))

/-- A positive root of the literal deviation sum always exists.
The two bounding values need not be the exact minimum and maximum. -/
theorem root_exists (g:Generator){n:ℕ}(x:Fin (n+1)→ℝ)(hx:Positive x):
    ∃y:ℝ,0<y ∧ F g x y=0:=by
  let l:ℝ:=(∑i,(x i)⁻¹)⁻¹
  let u:ℝ:=∑i,x i
  have invsum:0<∑i,(x i)⁻¹:=Finset.sum_pos (fun i hi=>inv_pos.mpr (hx i)) Finset.univ_nonempty
  have lp:0<l:=inv_pos.mpr invsum
  have lower:∀i,l≤x i:=by
    intro i
    have X:(x i)⁻¹≤∑j,(x j)⁻¹:=Finset.single_le_sum (fun j hj=>inv_nonneg.mpr (hx j).le) (Finset.mem_univ i)
    dsimp [l]
    exact (inv_le_comm₀ invsum (hx i)).mpr X
  have upper:∀i,x i≤u:=fun i=>Finset.single_le_sum (fun j hj=>(hx j).le) (Finset.mem_univ i)
  have ul:l≤u:=(lower 0).trans (upper 0)
  have up:0<u:=lp.trans_le ul
  have A:ContinuousOn (F g x) (Icc l u):=(F_cont g x hx).mono (fun y hy=>lp.trans_le hy.1)
  have zmem:0∈Icc (F g x u) (F g x l):=⟨F_nonpos_at g x hx up upper,F_nonneg_at g x hx lp lower⟩
  obtain ⟨y,hy,hzero⟩:=intermediate_value_Icc' ul A zmem
  exact ⟨y,lp.trans_le hy.1,hzero⟩

lemma root_unique (g:Generator){n:ℕ}(x:Fin (n+1)→ℝ)(hx:Positive x)
    {y z:ℝ}(hy:0<y)(hz:0<z)(h1:F g x y=0)(h2:F g x z=0):y=z:=by
  by_contra H
  rcases lt_or_gt_of_ne H with H|H
  · have L:=F_strictAnti g x hx hy hz H
    linarith
  · have L:=F_strictAnti g x hx hz hy H
    linarith

def Mean := ∀ n:ℕ,(Fin (n+1)→ℝ)→ℝ

/-- Totalized outside the positive domain; only positive vectors appear
in theorems. The unique root is selected with classical choice. -/
def mean (g:Generator):Mean:=by
  classical
  exact fun n x=>if hx:Positive x then (root_exists g x hx).choose else 0

lemma mean_spec (g:Generator){n:ℕ}(x:Fin (n+1)→ℝ)(hx:Positive x):
    0<mean g n x ∧ F g x (mean g n x)=0:=by
  unfold mean
  rw [dif_pos hx]
  exact (root_exists g x hx).choose_spec

lemma le_mean_of_nonneg (g:Generator){n:ℕ}(x:Fin (n+1)→ℝ)(hx:Positive x)
    {y:ℝ}(hy:0<y)(H:0≤F g x y):y≤mean g n x:=by
  by_contra! h
  have Q:=mean_spec g x hx
  have L:=F_strictAnti g x hx Q.1 hy h
  linarith [Q.2]

lemma mean_le_of_nonpos (g:Generator){n:ℕ}(x:Fin (n+1)→ℝ)(hx:Positive x)
    {y:ℝ}(hy:0<y)(H:F g x y≤0):mean g n x≤y:=by
  by_contra! h
  have Q:=mean_spec g x hx
  have L:=F_strictAnti g x hx hy Q.1 h
  linarith [Q.2]

theorem mean_homogeneous (g:Generator){n:ℕ}(x:Fin (n+1)→ℝ)(hx:Positive x)
    {a:ℝ}(ha:0<a):
    mean g n (fun i=>a*x i)=a*mean g n x:=by
  have haX:Positive (fun i=>a*x i):=fun i=>mul_pos ha (hx i)
  have Q:=mean_spec g x hx
  have R:=mean_spec g (fun i=>a*x i) haX
  apply root_unique g (fun i=>a*x i) haX R.1 (mul_pos ha Q.1) R.2
  unfold F
  have E:∀i:Fin (n+1),a*x i/(a*mean g n x)=x i/mean g n x:=fun i=>by field_simp [ha.ne',Q.1.ne']
  simp_rw [E]
  exact Q.2

/-- The actual power mean, including the geometric case. -/
def powerMean (p:ℝ){n:ℕ}(x:Fin (n+1)→ℝ):ℝ:=
  if p=0 then Real.exp ((∑i,Real.log (x i))/((n:ℝ)+1))
  else ((∑i,(x i)^p)/((n:ℝ)+1))^(1/p)

lemma powerMean_pos {p:ℝ}{n:ℕ}(x:Fin (n+1)→ℝ)(hx:Positive x):0<powerMean p x:=by
  unfold powerMean
  split_ifs
  · exact Real.exp_pos _
  · exact Real.rpow_pos_of_pos (div_pos
      (Finset.sum_pos (fun i hi=>Real.rpow_pos_of_pos (hx i) _) Finset.univ_nonempty) (by positivity)) _

lemma powerMean_rpow {p:ℝ}(hp:p≠0){n:ℕ}(x:Fin (n+1)→ℝ)(hx:Positive x):
    (powerMean p x)^p=(∑i,(x i)^p)/((n:ℝ)+1):=by
  unfold powerMean
  rw [if_neg hp,←Real.rpow_mul (div_nonneg (Finset.sum_nonneg (fun i hi=>Real.rpow_nonneg (hx i).le _)) (by positivity))]
  rw [one_div_mul_cancel hp,Real.rpow_one]

def initialVector (x:ℕ→ℝ)(n:ℕ):Fin (n+1)→ℝ:=fun i=>x i.val

def HardyBound (M:Mean)(H:ℝ):Prop:=
  ∀ x:ℕ→ℝ,(∀i,0<x i)→Summable x→
    Summable (fun n=>M n (initialVector x n)) ∧ (∑'n,M n (initialVector x n))≤H*(∑'n,x n)

def HardyConstant (M:Mean)(H:ℝ):Prop:=HardyBound M H ∧ ∀C:ℝ,HardyBound M C→H≤C

end
end HardyDev

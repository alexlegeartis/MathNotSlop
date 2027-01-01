import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace ZE
open Set Filter
open scoped BigOperators Topology

structure Prob (W:ℕ) where
  val : Fin W → ℝ
  nonneg : ∀ i,0≤val i
  sum_one : ∑ i,val i=1

instance {W:ℕ} : CoeFun (Prob W) (fun _=>Fin W→ℝ) := ⟨Prob.val⟩

lemma coord_le_one {W:ℕ} (p:Prob W) (i:Fin W) : p i≤1:=by
  rw [←p.sum_one]
  exact Finset.single_le_sum (fun j _=>p.nonneg j) (Finset.mem_univ i)

/-- Tempesta Definition 4.1, allowing the full real-valued class on (0,∞).
    The group law is induced by this strictly increasing logarithm. -/
structure GroupLog where
  L : ℝ→ℝ
  continuous_pos : ContinuousOn L (Ioi 0)
  strictMono_pos : StrictMonoOn L (Ioi 0)
  strictConcave_pos : StrictConcaveOn ℝ (Ioi 0) L
  one_zero : L 1=0

lemma L_nonneg {G:GroupLog} {x:ℝ} (hx:1≤x) : 0≤G.L x:=by
  rw [←G.one_zero]
  exact G.strictMono_pos.monotoneOn (by norm_num) (show 0<x by linarith) hx
lemma L_pos {G:GroupLog} {x:ℝ} (hx:1<x) : 0<G.L x:=by
  rw [←G.one_zero]
  exact G.strictMono_pos (by norm_num) (show 0<x by linarith) hx
lemma L_nonpos {G:GroupLog} {x:ℝ} (hx:0<x) (hx1:x≤1) : G.L x≤0:=by
  rw [←G.one_zero]
  exact G.strictMono_pos.monotoneOn hx (by norm_num) hx1
lemma L_neg {G:GroupLog} {x:ℝ} (hx:0<x) (hx1:x<1) : G.L x<0:=by
  rw [←G.one_zero]
  exact G.strictMono_pos hx (by norm_num) hx1

noncomputable def power {W:ℕ} (α:ℝ) (p:Prob W) : ℝ:=∑ i,(p i)^α
noncomputable def uniformPower (α:ℝ) (W:ℕ) : ℝ:=(W:ℝ)^(1-α)
noncomputable def Z {W:ℕ} (G:GroupLog) (α:ℝ) (p:Prob W) : ℝ:=G.L (power α p)/(1-α)
noncomputable def Zmax (G:GroupLog) (α:ℝ) (W:ℕ) : ℝ:=G.L (uniformPower α W)/(1-α)
noncomputable def tv {W:ℕ} (p q:Prob W) : ℝ:=(∑ i,|p i-q i|)/2
noncomputable def chg {W:ℕ} (G:GroupLog) (α:ℝ) (p q:Prob W) : ℝ:=
  |G.L (power α p)-G.L (power α q)|/|G.L (uniformPower α W)|
noncomputable def values (G:GroupLog) (α t:ℝ) : Set ℝ:=
  {r|∃ W:ℕ,2≤W ∧ ∃ p q:Prob W,tv p q≤t ∧ chg G α p q=r}
noncomputable def omega (G:GroupLog) (α t:ℝ) : ℝ:=sSup (values G α t)

def Stable (G:GroupLog) (α:ℝ) : Prop :=
  ∀ ε:ℝ,0<ε→∃ δ:ℝ,0<δ ∧ ∀ W:ℕ,2≤W→∀ p q:Prob W,tv p q≤δ→chg G α p q<ε

def FullRange (G:GroupLog) (α:ℝ) : Prop :=
  ∀ t:ℝ,0<t→t≤1→ omega G α t=1

lemma tv_nonneg {W:ℕ} (p q:Prob W) : 0≤tv p q:=by
  unfold tv; positivity
lemma tv_symm {W:ℕ} (p q:Prob W) : tv p q=tv q p:=by
  unfold tv
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [abs_sub_comm]
lemma tv_self {W:ℕ} (p:Prob W) : tv p p=0:=by simp [tv]

noncomputable def gain {W:ℕ} (p q:Prob W) (i:Fin W):ℝ:=max (p i-q i) 0
lemma gain_nonneg {W:ℕ} (p q:Prob W) (i:Fin W) : 0≤gain p q i:=le_max_right _ _
lemma gain_bound {W:ℕ} (p q:Prob W) (i:Fin W) : p i≤q i+gain p q i:=by
  unfold gain
  linarith [le_max_left (p i-q i) (0:ℝ)]
lemma gain_sum {W:ℕ} (p q:Prob W) : ∑ i,gain p q i=tv p q:=by
  have E:∀ i:Fin W, gain p q i=(|p i-q i|+(p i-q i))/2:=by
    intro i
    unfold gain
    by_cases h:0≤p i-q i
    · rw [max_eq_left h,abs_of_nonneg h]; ring
    · rw [max_eq_right (le_of_not_ge h),abs_of_neg (lt_of_not_ge h)]; ring
  simp_rw [E]
  rw [←Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,p.sum_one,q.sum_one]
  simp [tv]

noncomputable def uniform (W:ℕ) (hW:0<W) : Prob W where
  val:=fun _=>1/(W:ℝ)
  nonneg:=fun _=>by positivity
  sum_one:=by simp [Finset.sum_const, nsmul_eq_mul, (by exact_mod_cast hW.ne' : (W:ℝ)≠0)]

noncomputable def spike (n:ℕ) (u:ℝ) (u0:0≤u) (u1:u≤1) : Prob (n+1+1) where
  val:=Fin.cases (motive:=fun _=>ℝ) u (fun _=>(1-u)/((n+1:ℕ):ℝ))
  nonneg:=by
    intro i
    refine Fin.cases u0 (fun j=>?_) i
    simp only [Fin.cases_succ]; positivity
  sum_one:=by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn:((n+1:ℕ):ℝ)≠0:=by positivity
    field_simp
    <;> ring

lemma spike_power (n:ℕ) {u α:ℝ} (u0:0≤u) (u1:u≤1) (ha:0<α) :
    power α (spike n u u0 u1)=u^α+(1-u)^α*((n+1:ℕ):ℝ)^(1-α):=by
  unfold power spike
  change (∑ i:Fin (n+1+1),(Fin.cases (motive:=fun _=>ℝ) u (fun _=>(1-u)/((n+1:ℕ):ℝ)) i)^α)=_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn:0<((n+1:ℕ):ℝ):=by positivity
  rw [Real.div_rpow (by linarith : 0≤1-u) hn.le, Real.rpow_sub hn, Real.rpow_one]
  ring

lemma spike_tv (n:ℕ) {u v:ℝ} (u0:0≤u) (u1:u≤1) (v0:0≤v) (v1:v≤1) :
    tv (spike n u u0 u1) (spike n v v0 v1)=|u-v|:=by
  unfold tv spike
  change (∑ i:Fin (n+1+1), |Fin.cases (motive:=fun _=>ℝ) u (fun _=>(1-u)/((n+1:ℕ):ℝ)) i-
      Fin.cases (motive:=fun _=>ℝ) v (fun _=>(1-v)/((n+1:ℕ):ℝ)) i|)/2=_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn:0<((n+1:ℕ):ℝ):=by positivity
  rw [←sub_div,show (1-u)-(1-v)=v-u by ring,abs_div,abs_of_pos hn,abs_sub_comm v u]
  field_simp
  <;> ring

lemma uniform_power (W:ℕ) (hW:0<W) (α:ℝ) : power α (uniform W hW)=uniformPower α W:=by
  unfold power uniform uniformPower
  change (∑ i:Fin W,(1/(W:ℝ))^α)=(W:ℝ)^(1-α)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn:0<(W:ℝ):=by positivity
  rw [Real.div_rpow zero_le_one hn.le,Real.one_rpow,Real.rpow_sub hn,Real.rpow_one]
  ring

lemma chg_eq_Z {W:ℕ} (G:GroupLog) {α:ℝ} (ha:α≠1) (p q:Prob W)
    (hz:0<Zmax G α W) :
    chg G α p q=|Z G α p-Z G α q|/Zmax G α W:=by
  have hne:1-α≠0:=sub_ne_zero.mpr (Ne.symm ha)
  have he:|Zmax G α W|=Zmax G α W:=abs_of_pos hz
  conv_rhs => rw [←he]
  unfold chg Z Zmax
  rw [←sub_div,abs_div,abs_div]
  have hd:|1-α|≠0:=abs_ne_zero.mpr hne
  rw [div_div_div_cancel_right₀ hd]
end ZE

import Power
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.MeanInequalitiesPow
namespace ZE
open Set Filter
open scoped BigOperators Topology

noncomputable def lp {W:ℕ} (α:ℝ) (p:Prob W) : ℝ:=(power α p)^(1/α)

lemma sum_pow_high {ι:Type*} (S:Finset ι) (f:ι→ℝ) (hf:∀ i,0≤f i) {α:ℝ} (ha:1<α) :
    (∑ i∈S,f i^α)≤(∑ i∈S,f i)^α:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [Real.zero_rpow (by linarith : α≠0)]
  | @insert i T hi IH=>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (add_le_add_right IH (f i^α)).trans (Real.add_rpow_le_rpow_add (hf i)
      (Finset.sum_nonneg fun j _=>hf j) ha.le)

lemma lp_pos {W:ℕ} {α:ℝ} (ha:0<α) (p:Prob W) : 0<lp α p:=
  Real.rpow_pos_of_pos (power_pos ha p) _
lemma lp_le_one {W:ℕ} (hW:0<W) {α:ℝ} (ha:1<α) (p:Prob W) : lp α p≤1:=by
  unfold lp
  exact Real.rpow_le_one (power_pos (by linarith) p).le (high_range hW ha p).2 (by positivity)
lemma lp_pow {W:ℕ} {α:ℝ} (ha:0<α) (p:Prob W) : (lp α p)^α=power α p:=by
  unfold lp
  rw [←Real.rpow_mul (power_pos ha p).le,show 1/α*α=1 by field_simp, Real.rpow_one]

lemma lp_oneway {W:ℕ} {α:ℝ} (ha:1<α) (p q:Prob W) : lp α p≤lp α q+tv p q:=by
  have ha0:0<α:=by linarith
  have hP:power α p≤∑ i:Fin W,(q i+gain p q i)^α:=
    Finset.sum_le_sum (fun i _=>Real.rpow_le_rpow (p.nonneg i) (gain_bound p q i) ha0.le)
  have H:=Real.rpow_le_rpow (power_pos ha0 p).le hP (by positivity : 0≤1/α)
  have Hm:=Real.Lp_add_le_of_nonneg (s:=Finset.univ) (f:=fun i=>q i) (g:=gain p q) ha.le
    (fun i _=>q.nonneg i) (fun i _=>gain_nonneg p q i)
  have Hg:=sum_pow_high Finset.univ (gain p q) (gain_nonneg p q) ha
  have J:=Real.rpow_le_rpow (Finset.sum_nonneg fun i (_:i∈Finset.univ)=>Real.rpow_nonneg (gain_nonneg p q i) α)
    Hg (by positivity : 0≤1/α)
  rw [←Real.rpow_mul (Finset.sum_nonneg fun i (_:i∈Finset.univ)=>gain_nonneg p q i),
    show α*(1/α)=1 by field_simp,Real.rpow_one,gain_sum] at J
  exact (H.trans Hm).trans (add_le_add_right J (lp α q))

lemma lp_diff {W:ℕ} {α:ℝ} (ha:1<α) (p q:Prob W) :
    |lp α p-lp α q|≤tv p q:=by
  have H:=lp_oneway ha p q
  have J:=lp_oneway ha q p
  rw [tv_symm q p] at J
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma nat_succ_real_atTop : Tendsto (fun n:ℕ=>((n+1:ℕ):ℝ)) atTop atTop:=by
  exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
lemma nat_succ2_real_atTop : Tendsto (fun n:ℕ=>((n+1+1:ℕ):ℝ)) atTop atTop:=by
  exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)

lemma uniformPower_tendsto_zero {α:ℝ} (ha:1<α) :
    Tendsto (fun n:ℕ=>uniformPower α (n+1+1)) atTop (𝓝 0):=by
  unfold uniformPower
  simp_rw [show 1-α= -(α-1) by ring]
  exact (tendsto_rpow_neg_atTop (by linarith : 0<α-1)).comp nat_succ2_real_atTop

lemma spike_power_tendsto {α u:ℝ} (ha:1<α) (u0:0≤u) (u1:u≤1) :
    Tendsto (fun n:ℕ=>power α (spike n u u0 u1)) atTop (𝓝 (u^α)):=by
  have H: Tendsto (fun n:ℕ=>((n+1:ℕ):ℝ)^(1-α)) atTop (𝓝 0):=by
    simp_rw [show 1-α= -(α-1) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith : 0<α-1)).comp nat_succ_real_atTop
  have J : Tendsto (fun n:ℕ=>u^α+(1-u)^α*((n+1:ℕ):ℝ)^(1-α)) atTop
      (𝓝 (u^α+(1-u)^α*0)):=tendsto_const_nhds.add (tendsto_const_nhds.mul H)
  have E:∀ n:ℕ,power α (spike n u u0 u1)=u^α+(1-u)^α*((n+1:ℕ):ℝ)^(1-α):=
    fun n=>spike_power n u0 u1 (by linarith)
  simp_rw [E]
  simpa using J

lemma spike_lp_tendsto {α u:ℝ} (ha:1<α) (u0:0≤u) (u1:u≤1) :
    Tendsto (fun n:ℕ=>lp α (spike n u u0 u1)) atTop (𝓝 u):=by
  have ha0:0<α:=by linarith
  have C:Continuous (fun x:ℝ=>x^(1/α)) :=
    Real.continuous_rpow_const (by positivity)
  have H:= (C.continuousAt (x:=u^α)).tendsto.comp (spike_power_tendsto ha u0 u1)
  unfold lp
  change Tendsto _ _ (𝓝 ((u^α)^(1/α))) at H
  rw [←Real.rpow_mul u0,show α*(1/α)=1 by field_simp,Real.rpow_one] at H
  exact H

lemma spike_uniform_coord (n:ℕ) :
    ∀ i:Fin (n+1+1),
      (spike n (1/((n+1+1:ℕ):ℝ)) (by positivity) (by
        apply (div_le_one (by positivity : 0<((n+1+1:ℕ):ℝ))).mpr
        exact_mod_cast (show 1≤n+1+1 by omega))) i=
      (uniform (n+1+1) (by omega)) i:=by
  intro i
  have hn:0<((n+1:ℕ):ℝ):=by positivity
  have hm:0<((n+1+1:ℕ):ℝ):=by positivity
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · change (1-1/((n+1+1:ℕ):ℝ))/((n+1:ℕ):ℝ)=1/((n+1+1:ℕ):ℝ)
    field_simp
    push_cast
    ring

end ZE

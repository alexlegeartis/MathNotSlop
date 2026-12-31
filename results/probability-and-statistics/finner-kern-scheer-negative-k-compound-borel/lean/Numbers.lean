import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
noncomputable section
namespace FKS
open Filter Finset
open scoped BigOperators Topology

-- Exactly the masses of Finner–Kern–Scheer (3.10), with integer powers.
def weight (θ lam : ℝ) (k : ℤ) (n : ℕ) : ℝ :=
  (θ+lam*n)^((n:ℤ)+k-1)/(n.factorial:ℝ)*Real.exp (-θ-lam*n)
def normalizer (θ lam : ℝ) (k : ℤ) : ℝ := ∑' n : ℕ, weight θ lam k n
def mass (θ lam : ℝ) (k : ℤ) (n : ℕ) : ℝ := weight θ lam k n / normalizer θ lam k
def borel (lam : ℝ) (n : ℕ) : ℝ :=
  if n=0 then 0 else (lam*n)^(n-1)/(n.factorial:ℝ)*Real.exp (-lam*n)

theorem weight_pos {θ lam : ℝ} (hθ : 0<θ) (hlam : 0<lam) (k : ℤ) (n : ℕ) :
    0<weight θ lam k n := by unfold weight; positivity
theorem borel_nonneg {lam : ℝ} (hlam : 0<lam) (n : ℕ) : 0≤borel lam n := by unfold borel; split <;> positivity
theorem borel_pos {lam : ℝ} (hlam : 0<lam) {n : ℕ} (hn : 1≤n) : 0<borel lam n := by
  unfold borel
  rw [if_neg (by omega : n≠0)]
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  positivity

theorem exp_power_bound {θ lam : ℝ} (hθ : 0<θ) (hlam : 0<lam) {n : ℕ} (hn : 1≤n) :
    (1+θ/(lam*n))^(n-1)≤Real.exp (θ/lam) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let x := θ/(lam*n)
  have hx : 0<x := by unfold x; positivity
  have he : 1+x≤Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
  have hcast : ((n-1:ℕ):ℝ)≤n := by exact_mod_cast (Nat.sub_le n 1)
  have hmul : (n:ℝ)*x=θ/lam := by unfold x; field_simp
  calc
    _ ≤ (Real.exp x)^(n-1) := pow_le_pow_left₀ (by change 0≤1+x; positivity) he _
    _ = Real.exp (((n-1:ℕ):ℝ)*x) := by rw [Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [←hmul]; exact mul_le_mul_of_nonneg_right hcast hx.le)

theorem weight_factor {θ lam : ℝ} (hθ : 0<θ) (hlam : 0<lam) (k : ℤ) {n : ℕ} (hn : 1≤n) :
    weight θ lam k n = borel lam n * Real.exp (-θ) * (1+θ/(lam*n))^(n-1) * (θ+lam*n)^k := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hLn : 0<lam*(n:ℝ) := by positivity
  have hA : 0<θ+lam*n := by positivity
  have he : (n:ℤ)+k-1=((n-1:ℕ):ℤ)+k := by omega
  have hh : θ+lam*n=(lam*n)*(1+θ/(lam*n)) := by field_simp; ring
  have hp : (θ+lam*n)^(n-1) = (lam*n)^(n-1)*(1+θ/(lam*n))^(n-1) := by
    rw [←mul_pow,←hh]
  unfold weight borel
  rw [if_neg (by omega : n≠0),he,zpow_add₀ hA.ne',zpow_natCast,hp,show -θ-lam*n= -θ+(-lam*n) by ring,Real.exp_add]
  ring

-- Uniform coefficient obstruction: for large n, ratio weight/borel is O(1/n).
def C (θ lam : ℝ) := Real.exp (-θ+θ/lam)
theorem weight_upper {θ lam : ℝ} (hθ : 0<θ) (hlam : 0<lam) {k : ℤ} (hk : k≤ -1)
    {n : ℕ} (hn : 1≤n) (hlarge : 1≤lam*n) :
    weight θ lam k n ≤ borel lam n * (C θ lam/(lam*n)) := by
  have hLn : 0<lam*(n:ℝ) := by linarith
  have hA : 0<θ+lam*n := by positivity
  have hA1 : 1≤θ+lam*n := by linarith
  have hp:=exp_power_bound hθ hlam hn
  have hz : (θ+lam*n)^k ≤ (lam*n)⁻¹ := by
    calc
      _≤(θ+lam*n)^(-1:ℤ) := zpow_le_zpow_right₀ hA1 hk
      _=(θ+lam*n)⁻¹ := zpow_neg_one _
      _≤_ := (inv_le_inv₀ hA hLn).2 (by linarith)
  rw [weight_factor hθ hlam k hn]
  have hb:=borel_nonneg hlam n
  calc
    _≤borel lam n*Real.exp (-θ)*Real.exp (θ/lam)*(lam*n)⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hz (by positivity) (by positivity)
    _=borel lam n*(C θ lam/(lam*n)) := by unfold C; rw [Real.exp_add]; ring

-- Elementary geometric comparison for Borel masses, so normalization does
-- not depend on assuming that the purported compound representation exists.
theorem borel_succ_factor {lam : ℝ} (hlam : 0<lam) {n : ℕ} (hn : 1≤n) :
    borel lam (n+1)=borel lam n*(lam*Real.exp (-lam))*(1+1/(n:ℝ))^(n-1) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hh : lam*((n:ℝ)+1)=(lam*n)*(1+1/(n:ℝ)) := by field_simp <;> ring
  have hpow : (lam*((n:ℝ)+1))^(n-1)=(lam*n)^(n-1)*(1+1/(n:ℝ))^(n-1) := by rw [←mul_pow,←hh]
  have hfact : (n.factorial:ℝ)≠0 := by positivity
  have hn1 : (n:ℝ)+1≠0 := by positivity
  unfold borel
  rw [if_neg (by omega : n+1≠0),if_neg (by omega : n≠0),Nat.add_sub_cancel,
      Nat.factorial_succ]
  push_cast
  have hp : (lam*((n:ℝ)+1))^n=(lam*((n:ℝ)+1))^(n-1)*(lam*((n:ℝ)+1)) := by
    rw [←pow_succ,Nat.sub_add_cancel hn]
  rw [hp,hpow,show -lam*((n:ℝ)+1)= -lam*n + (-lam) by ring,Real.exp_add]
  field_simp [hfact,hn1]
  <;> ring

def geomRatio (lam : ℝ) := lam*Real.exp (1-lam)
theorem geomRatio_lt_one {lam : ℝ} (hlam : 0<lam) (hlam1 : lam<1) : 0<geomRatio lam ∧ geomRatio lam<1 := by
  unfold geomRatio
  refine ⟨by positivity,?_⟩
  have hh:=Real.add_one_lt_exp (show lam-1≠0 by linarith)
  have h : lam<Real.exp (lam-1) := by linarith
  have h' := mul_lt_mul_of_pos_right h (Real.exp_pos (1-lam))
  rwa [←Real.exp_add,show (lam-1)+(1-lam)=0 by ring,Real.exp_zero] at h'

theorem borel_succ_le {lam : ℝ} (hlam : 0<lam) {n : ℕ} (hn : 1≤n) :
    borel lam (n+1)≤borel lam n*geomRatio lam := by
  rw [borel_succ_factor hlam hn]
  have h := exp_power_bound (θ:=1) (lam:=1) (by norm_num) (by norm_num) hn
  norm_num at h
  have hh := mul_le_mul_of_nonneg_left h (show 0≤borel lam n*(lam*Real.exp (-lam)) by
    exact mul_nonneg (borel_nonneg hlam n) (by positivity))
  calc
    _≤borel lam n*(lam*Real.exp (-lam))*Real.exp 1 := by simpa only [one_div] using hh
    _=borel lam n*geomRatio lam := by unfold geomRatio; rw [show 1-lam= -lam+1 by ring,Real.exp_add]; ring

theorem borel_geometric {lam : ℝ} (hlam : 0<lam) (n : ℕ) :
    borel lam (n+1)≤borel lam 1*(geomRatio lam)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _≤borel lam (n+1)*geomRatio lam := borel_succ_le hlam (by omega)
      _≤(borel lam 1*(geomRatio lam)^n)*geomRatio lam := mul_le_mul_of_nonneg_right ih (by unfold geomRatio; positivity)
      _=_ := by rw [pow_succ]; ring

theorem borel_summable {lam : ℝ} (hlam : 0<lam) (hlam1 : lam<1) : Summable (borel lam) := by
  apply (summable_nat_add_iff (f:=borel lam) 1).1
  have hr:=geomRatio_lt_one hlam hlam1
  exact Summable.of_nonneg_of_le (fun n=>borel_nonneg hlam (n+1)) (borel_geometric hlam)
    ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left (borel lam 1))

theorem weight_summable {θ lam : ℝ} (hθ : 0<θ) (hlam : 0<lam) (hlam1 : lam<1) {k : ℤ} (hk : k≤ -1) :
    Summable (weight θ lam k) := by
  obtain ⟨N,hN⟩:=exists_nat_gt (max 1 (1/lam))
  have hN1 : 1≤N := by
    have hh : (1:ℝ)<N := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast hh.le
  have hNlam : 1≤lam*N := by
    have hh : 1/lam<(N:ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have h := (div_lt_iff₀ hlam).mp hh
    linarith [h]
  apply (summable_nat_add_iff (f:=weight θ lam k) N).1
  have hb := (summable_nat_add_iff (f:=borel lam) N).2 (borel_summable hlam hlam1)
  apply Summable.of_nonneg_of_le (fun n=>(weight_pos hθ hlam k (n+N)).le) _ (hb.mul_right (C θ lam))
  intro n
  have hn : 1≤n+N := by omega
  have hlarge : 1≤lam*((n+N:ℕ):ℝ) := by push_cast; nlinarith
  have hh := weight_upper hθ hlam hk hn hlarge
  have hc : 0<C θ lam := Real.exp_pos _
  have hdiv : C θ lam/(lam*((n+N:ℕ):ℝ))≤C θ lam := (div_le_iff₀ (by linarith : 0<lam*((n+N:ℕ):ℝ))).2
    (by nlinarith [mul_le_mul_of_nonneg_left hlarge hc.le])
  exact hh.trans (mul_le_mul_of_nonneg_left hdiv (borel_nonneg hlam _))

theorem normalizer_pos {θ lam : ℝ} (hθ : 0<θ) (hlam : 0<lam) (hlam1 : lam<1) {k : ℤ} (hk : k≤ -1) :
    0<normalizer θ lam k := by
  have hs:=weight_summable hθ hlam hlam1 hk
  unfold normalizer
  exact (weight_pos hθ hlam k 0).trans_le (hs.le_tsum 0 fun n _=>(weight_pos hθ hlam k n).le)

theorem mass_pos {θ lam : ℝ} (hθ : 0<θ) (hlam : 0<lam) (hlam1 : lam<1) {k : ℤ} (hk : k≤ -1) (n : ℕ) :
    0<mass θ lam k n := div_pos (weight_pos hθ hlam k n) (normalizer_pos hθ hlam hlam1 hk)

theorem mass_sums_one {θ lam : ℝ} (hθ : 0<θ) (hlam : 0<lam) (hlam1 : lam<1) {k : ℤ} (hk : k≤ -1) :
    HasSum (mass θ lam k) 1 := by
  have hs:=weight_summable hθ hlam hlam1 hk
  have hh:=hs.hasSum.div_const (normalizer θ lam k)
  change HasSum (mass θ lam k) (normalizer θ lam k / normalizer θ lam k) at hh
  rwa [div_self (normalizer_pos hθ hlam hlam1 hk).ne'] at hh

-- For every positive q there is an n with p_n<q·Borel_lam(n).
theorem mass_not_dominating {θ lam : ℝ} (hθ : 0<θ) (hlam : 0<lam) (hlam1 : lam<1) {k : ℤ} (hk : k≤ -1)
    {q : ℝ} (hq : 0<q) :
    ∃ n : ℕ, 1≤n ∧ mass θ lam k n < q*borel lam n := by
  have hS:=normalizer_pos hθ hlam hlam1 hk
  have hc : 0<C θ lam := Real.exp_pos _
  obtain ⟨n,hn⟩:=exists_nat_gt (max (max 1 (1/lam)) (C θ lam/(q*normalizer θ lam k*lam)))
  have hn1 : 1≤n := by
    have hh : (1:ℝ)<n := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hn)
    exact_mod_cast hh.le
  have hlarge : 1≤lam*n := by
    have hh : 1/lam<(n:ℝ) := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hn)
    linarith [(div_lt_iff₀ hlam).mp hh]
  have hqN := (div_lt_iff₀ (by positivity : 0<q*normalizer θ lam k*lam)).mp ((le_max_right _ _).trans_lt hn)
  have hB := borel_pos hlam hn1
  have hC : C θ lam/(lam*n)<q*normalizer θ lam k := (div_lt_iff₀ (by linarith : 0<lam*(n:ℝ))).2 (by nlinarith)
  have hu := weight_upper hθ hlam hk hn1 hlarge
  refine ⟨n,hn1,(div_lt_iff₀ hS).2 ?_⟩
  exact hu.trans_lt (by convert mul_lt_mul_of_pos_left hC hB using 1 <;> ring)

#print axioms FKS.weight_factor
#print axioms FKS.weight_upper
#print axioms FKS.borel_summable
#print axioms FKS.normalizer_pos
#print axioms FKS.mass_sums_one
#print axioms FKS.mass_not_dominating

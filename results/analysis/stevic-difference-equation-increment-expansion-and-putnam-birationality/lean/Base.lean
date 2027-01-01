import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
open Filter Set Topology
noncomputable section
namespace Stevic

def Sol (r : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ n,0<x n) ∧ ∀ n,x (n+2)=1+(x (n+1))^(1+r)/(x n)^r

def d (x : ℕ → ℝ) (n : ℕ) := x n - x (n-1)
def u (x : ℕ → ℝ) (n : ℕ) := x (n+1)/x n

def A (r : ℝ) := 1/(1-r)
def C2 (r : ℝ) := r*(1+r)/2
def C3 (r : ℝ) := r*(1+r)*(2+r)/6
def B (r : ℝ) := C2 r*(A r)^2
def D (r : ℝ) := -(B r)^2/A r
def E (r C : ℝ) := A r*(B r+C2 r*(2*B r-C)+C3 r*A r)

theorem d_succ (x : ℕ → ℝ) (n : ℕ) : d x (n+1)=x (n+1)-x n := by simp [d]

theorem rec_mul {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (n : ℕ) :
    x (n+2)=1+x (n+1)*(u x n)^r := by
  rw [h.2 n]
  unfold u
  rw [Real.rpow_add (h.1 _),Real.rpow_one,Real.div_rpow (h.1 _).le (h.1 _).le, mul_div_assoc]

theorem u_step {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (n : ℕ) :
    u x (n+1)=1/x (n+1)+(u x n)^r := by
  unfold u at *
  rw [rec_mul h n]
  field_simp [(h.1 _).ne']
  rfl

theorem u_pos {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (n : ℕ) : 0 < u x n :=
  div_pos (h.1 _) (h.1 _)

theorem x_gt_one {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (n : ℕ) : 1 < x (n+2) := by
  rw [rec_mul h n]
  exact lt_add_of_pos_right _ (mul_pos (h.1 _) (Real.rpow_pos_of_pos (u_pos h n) _))

theorem d_step {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (n : ℕ) :
    d x (n+2)=1+x (n+1)*((u x n)^r-1) := by
  rw [show n+2=n+1+1 by omega,d_succ,← show n+2=n+1+1 by omega,rec_mul h n]
  ring

theorem some_up {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) : ∃ n, x n ≤ x (n+1) := by
  by_contra! hn
  have ha : Antitone x := antitone_nat_of_succ_le fun n => (hn n).le
  have hbd : BddBelow (range x) := by
    refine ⟨0,?_⟩
    rintro y ⟨n,rfl⟩
    exact (h.1 n).le
  let L := ⨅ n,x n
  have ht : Tendsto x atTop (𝓝 L) := tendsto_atTop_ciInf ha hbd
  have hL : 1 ≤ L := ge_of_tendsto ht (eventually_atTop.2 ⟨2,fun n hn => by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm]; exact (x_gt_one h m).le⟩)
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have ht1 := ht.comp (tendsto_add_atTop_nat 1)
  have ht2 := ht.comp (tendsto_add_atTop_nat 2)
  have htU : Tendsto (u x) atTop (𝓝 1) := by
    have H := ht1.div ht hL0.ne'
    change Tendsto (fun n : ℕ=>x (n+1)/x n) atTop (𝓝 (L/L)) at H
    change Tendsto (fun n : ℕ=>x (n+1)/x n) atTop (𝓝 1)
    simpa [hL0.ne'] using H
  have htR := htU.rpow_const (p:=r) (by exact Or.inl one_ne_zero)
  have htZ := (ht1.mul htR).const_add 1
  have he : Tendsto (fun n => x (n+2)) atTop (𝓝 (1+L)) := by
    have H : Tendsto (fun n : ℕ=>1+x (n+1)*(u x n)^r) atTop (𝓝 (1+L)) := by simpa [Function.comp_def,Pi.mul_apply] using htZ
    exact H.congr (fun n => (rec_mul h n).symm)
  have heq := tendsto_nhds_unique ht2 he
  linarith

theorem u_ge_one_iff {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (n : ℕ) :
    1 ≤ u x n ↔ x n ≤ x (n+1) := by unfold u; rw [le_div_iff₀ (h.1 n),one_mul]

theorem growth_step {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0 ≤ r) {n : ℕ}
    (hu : x n ≤ x (n+1)) : 1 ≤ x (n+2)-x (n+1) := by
  have hU := (u_ge_one_iff h n).2 hu
  rw [rec_mul h n]
  nlinarith [mul_nonneg (h.1 (n+1)).le (sub_nonneg.mpr (Real.one_le_rpow hU hr))]

theorem eventually_inc {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ x (n+1)-x n := by
  obtain ⟨m,hm⟩ := some_up h
  refine ⟨m+1,?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact growth_step h hr hm
  | succ k hk ih =>
    exact growth_step h hr (by linarith)

theorem lower_linear {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0 ≤ r) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)/2 ≤ x n := by
  obtain ⟨N,hN⟩ := eventually_inc h hr
  have hh : ∀ n ≥ N, (n:ℝ)-(N:ℝ) ≤ x n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simpa using (h.1 N).le
    | succ k hk ih =>
      have hinc := hN k hk
      push_cast
      linarith
  filter_upwards [eventually_ge_atTop (2*N)] with n hn
  have h1 := hh n (by omega)
  have h2 : (2*N:ℕ) ≤ n := hn
  exact (show (n:ℝ)/2 ≤ x n by
    have H : (2:ℝ)*(N:ℝ) ≤ (n:ℝ) := by exact_mod_cast h2
    linarith)

theorem bernoulli {r v : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hv : 1 ≤ v) :
    v^r - 1 ≤ r*(v-1) := by
  have hh := rpow_one_add_le_one_add_mul_self (s:=v-1) (by linarith : -1≤v-1) hr hr'
  have he : 1+(v-1)=v := by ring
  rw [he] at hh
  linarith

theorem d_upper {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {n : ℕ} (hu : 1 ≤ u x n) :
    d x (n+2) ≤ 1+r*u x n*d x (n+1) := by
  rw [d_step h n,d_succ]
  have hh := bernoulli hr hr' hu
  have he : x (n+1)*(u x n-1)=u x n*(x (n+1)-x n) := by
    unfold u; field_simp [(h.1 _).ne']
  have hh' := mul_le_mul_of_nonneg_left hh (h.1 (n+1)).le
  nlinarith [congrArg (fun z : ℝ => r*z) he]

theorem d_step_new {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) {n : ℕ} (hn : 1 ≤ n) :
    d x (n+1)=1+x n*((1-d x n/x n)^(-r)-1) := by
  have hidx : n-1+1=n := by omega
  have he := d_step h (n-1)
  rw [hidx,show n-1+2=n+1 by omega] at he
  rw [he]
  have hq : 1-d x n/x n = (u x (n-1))⁻¹ := by
    unfold d u
    rw [hidx,inv_div]
    field_simp [(h.1 _).ne']; ring
  rw [hq,Real.inv_rpow (u_pos h _).le,Real.rpow_neg (u_pos h _).le,inv_inv]

end Stevic

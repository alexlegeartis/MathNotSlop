module
public import Old
public import RealRace
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
@[expose] public section
open Set Finset
namespace DH

noncomputable def target (B : ℕ→Band) (m : ℕ→ℝ) (s : Segment) : ℝ :=
  match s with
  | .vertical n i _ => (if i=0 then 1 else (B i).α)*(m n)^8
  | .bridge r => (B (testSide r)).β*(m (3*r+1))^8+(B (testSide r)).σ*(m (3*r+1))^7

noncomputable def lengths (B : ℕ→Band) (m : ℕ→ℝ) : Segment→ℕ := fun s=>⌈target B m s⌉₊

def ScaleConditions (B : ℕ→Band) (m : ℕ→ℝ) : Prop :=
  (∀ n : ℕ,(n:ℝ)+4≤m n) ∧
  (∀ r,1<(B (testSide r)).α → 10*(1/m (3*r+1))^2<(B (testSide r)).α-1) ∧
  (∀ r, (B (testSide r)).single=false → 2≤(B (testSide r)).β*m (3*r+1))

theorem alpha_ge (b : Band) : 1≤b.α := by linarith [b.alpha_lower,b.beta_nonneg]
theorem scale_ge {B m} (h : ScaleConditions B m) (n : ℕ) : 4≤m n := by
  linarith [h.1 n, Nat.cast_nonneg (α:=ℝ) n]

theorem target_ge {B m} (h : ScaleConditions B m) (s : Segment) : 2≤target B m s := by
  cases s with
  | vertical n i hi =>
    have hm := scale_ge h n
    have hh : 1≤(if i=0 then 1 else (B i).α) := by split_ifs <;> simp [alpha_ge]
    have hp : (4:ℝ)^8≤(m n)^8 := pow_le_pow_left₀ (by norm_num) hm _
    have ht := le_mul_of_one_le_left (show 0≤(m n)^8 by positivity) hh
    change 2≤(if i=0 then 1 else (B i).α)*(m n)^8
    linarith
  | bridge r =>
    let b:=B (testSide r)
    let x:=m (3*r+1)
    have hx : 4≤x := scale_ge h _
    have hx7 : (4:ℝ)^7≤x^7 := pow_le_pow_left₀ (by norm_num) hx _
    change 2≤b.β*x^8+b.σ*x^7
    cases hs:b.single
    · have hβ : 2≤b.β*x := h.2.2 r hs
      have hh : 1≤b.β*x-1 := by linarith
      have hmul := le_mul_of_one_le_left (show 0≤x^7 by positivity) hh
      simp [Band.σ,hs]
      rw [show (b.β*x-1)*x^7 = b.β*x^8-x^7 by ring] at hmul
      linarith
    · have hb := mul_nonneg b.beta_nonneg (show 0≤x^8 by positivity)
      simp [Band.σ,hs]
      linarith

theorem lengths_ge {B m} (h : ScaleConditions B m) (s : Segment) : 2≤lengths B m s := by
  exact_mod_cast (target_ge h s).trans (Nat.le_ceil (target B m s))
theorem rounding {B m} (h : ScaleConditions B m) (s : Segment) :
    |(lengths B m s:ℝ)-target B m s|≤1 := by
  unfold lengths
  have hh := Nat.le_ceil (target B m s)
  have hc := Nat.ceil_lt_add_one (show 0≤target B m s by linarith [target_ge h s])
  rw [abs_of_nonneg (sub_nonneg.mpr hh)]
  linarith

namespace Run
variable {B : ℕ→Band} {m : ℕ→ℝ} {lam : ℝ} (R : Run (lengths B m) lam)
def Good (n : ℕ) : Prop :=
  R.oldRaw n ≤ (m n)^4/(2*((n:ℝ)+1)) ∧
  ∀ s,s.stage=n → |R.raw s-(lengths B m s:ℝ)|≤(m n)^6

theorem good_raw {n : ℕ} (hm : ScaleConditions B m) (hg : R.Good n) {s : Segment} (hs : s.stage=n) :
    |R.raw s-target B m s|≤(m n)^6+1 := by
  have hsum : R.raw s-target B m s =
    (R.raw s-(lengths B m s:ℝ))+((lengths B m s:ℝ)-target B m s) := by ring
  rw [hsum]
  exact (abs_add_le ..).trans (add_le_add (hg.2 s hs) (rounding hm s))
theorem good_old {N n : ℕ} (hm : ScaleConditions B m) (hN : R.SeedBefore N) (hn : N≤n) (hg : R.Good n) :
    ∀ v : Vertex (lengths B m),v.level≤n → R.time v≤(m n)^4 := by
  intro v hv
  apply (R.old_time_bound (lengths_ge hm) hN hn v hv).trans
  have hp : 0<2*((n:ℝ)+1) := by positivity
  have hh := (le_div_iff₀ hp).mp hg.1
  linarith
theorem good_vertical {n : ℕ} (hm : ScaleConditions B m) (hg : R.Good n)
    (i : ℕ) (hi : i≤active (n+1)) : (m n)^8-(m n)^6-1≤R.raw (.vertical n i hi) := by
  have hh := (abs_le.mp (R.good_raw hm hg (s:=.vertical n i hi) rfl)).1
  have hα : 1≤(if i=0 then 1 else (B i).α) := by split_ifs <;> simp [alpha_ge]
  have hmul := le_mul_of_one_le_left (show 0≤(m n)^8 by positivity) hα
  change -((m n)^6+1)≤R.raw (.vertical n i hi)-(if i=0 then 1 else (B i).α)*(m n)^8 at hh
  linarith
theorem good_time {N n : ℕ} (hm : ScaleConditions B m) (hN : R.SeedBefore N)
    (hn : N≤n) (hLam : lam≤(n:ℝ)+4) (hg : R.Good n) :
    (R.terminal_model (lengths_ge hm) hN).GoodTime n ((m n)^4) := by
  refine ⟨fun t ht=>R.good_old hm hN hn hg (.inl t) ht,?_⟩
  intro i hi
  have hx : 4≤m n := scale_ge hm n
  let x:=m n
  have hLam' : lam≤x := hLam.trans (hm.1 n)
  have h₀ : x^5≥1 := one_le_pow₀ (by linarith : 1≤x)
  have h₁ : x^6≥x^5 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have h₂ : x^8≥16*x^6 := by
    rw [show x^8=x^6*x^2 by ring]
    have : 16≤x^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (show 0≤x^6 by positivity)]
  have h₃ := mul_le_mul_of_nonneg_right hLam' (show 0≤x^4 by positivity)
  have hraw := R.good_vertical hm hg i hi
  change lam*x^4<R.raw (.vertical n i hi)
  nlinarith
end Run

theorem direct_error {lam : ℝ} (hlam : 1≤lam) (c : Bool) {x z W α : ℝ}
    (hx : 4≤x) (hz : 0≤z) (hz' : z≤x^4) (hW : |W-α*x^8|≤x^6+1) :
    |(z+W/rate lam c)/x^8-α/rate lam c|≤2*(1/x)^2 := by
  have hp : 0<x^8 := by positivity
  have hr := rate_bounds hlam c
  have hdiv : |(W-α*x^8)/rate lam c|≤x^6+1 := by
    rw [abs_div,abs_of_pos (rate_pos hlam c)]
    exact ((div_le_self (abs_nonneg _) hr.1).trans hW)
  have hsum : (z+W/rate lam c)/x^8-α/rate lam c =
      (z+(W-α*x^8)/rate lam c)/x^8 := by field_simp [ne_of_gt (show 0<x by linarith),ne_of_gt (rate_pos hlam c)] <;> ring
  have hx4 : 16≤x^4 := by have := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hx 4; norm_num at this ⊢; linarith
  have hx2 : 16≤x^2 := by nlinarith
  have hsum' : x^4+1≤x^6 := by nlinarith [mul_le_mul_of_nonneg_left hx2 (show 0≤x^4 by positivity),show x^6=x^4*x^2 by ring]
  rw [hsum,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  rw [show 2*(1/x)^2*x^8=2*x^6 by field_simp [ne_of_gt (show 0<x by linarith)] <;> ring]
  exact (abs_add_le ..).trans (by rw [abs_of_nonneg hz]; linarith)

theorem bridge_error {x W β σ : ℝ} (hx : 4≤x)
    (hW : |W-(β*x^8+σ*x^7)|≤x^6+1) :
    |W/x^8-(β+σ*(1/x))|≤2*(1/x)^2 := by
  have hp : 0<x^8 := by positivity
  have hh : W/x^8-(β+σ*(1/x))=(W-(β*x^8+σ*x^7))/x^8 := by field_simp [ne_of_gt (show 0<x by linarith)] <;> ring
  rw [hh,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  rw [show 2*(1/x)^2*x^8=2*x^6 by field_simp [ne_of_gt (show 0<x by linarith)] <;> ring]
  have h₁ : (4:ℝ)^6≤x^6 := pow_le_pow_left₀ (by norm_num) hx _
  linarith

#print axioms DH.target_ge
#print axioms DH.Run.good_time
#print axioms DH.direct_error
#print axioms DH.bridge_error
end DH

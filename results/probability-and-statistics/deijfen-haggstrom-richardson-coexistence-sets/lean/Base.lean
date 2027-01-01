module
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section
open Set
namespace DH

/-- A band is either a singleton (correction +1), or a nonempty open
interval with left endpoint ≥1 (correction -1). -/
structure Band where
  α : ℝ
  β : ℝ
  single : Bool
  beta_nonneg : 0≤β
  alpha_lower : 1+β≤α
  beta_zero : single=true ↔ β=0

def Band.σ (b : Band) : ℝ := if b.single then 1 else -1
def Band.mem (b : Band) (lam : ℝ) : Prop :=
  if b.single then lam=b.α else b.α/(1+b.β)<lam ∧ lam<b.α+b.β

def singletonBand (a : ℝ) (ha : 1≤a) : Band :=
  ⟨a,0,true,le_rfl,by linarith,by simp⟩
noncomputable def intervalBand (a c : ℝ) (ha : 1≤a) (hac : a<c) : Band := by
  let β := (c-a)/(1+a)
  have hb : 0<β := div_pos (sub_pos.mpr hac) (by linarith)
  refine ⟨a*(1+β),β,false,hb.le,?_,?_⟩
  · have := mul_nonneg (sub_nonneg.mpr ha) (by positivity : 0≤1+β)
    nlinarith
  · simp [ne_of_gt hb]
theorem singleton_mem (a : ℝ) (ha : 1≤a) (lam : ℝ) :
    (singletonBand a ha).mem lam ↔ lam=a := by simp [singletonBand,Band.mem]
theorem interval_mem (a c : ℝ) (ha : 1≤a) (hac : a<c) (lam : ℝ) :
    (intervalBand a c ha hac).mem lam ↔ a<lam ∧ lam<c := by
  let β := (c-a)/(1+a)
  have hb : 0<β := div_pos (sub_pos.mpr hac) (by linarith)
  have hβ : β*(1+a)=c-a := div_mul_cancel₀ _ (by linarith)
  have hα : a*(1+β)+β=c := by nlinarith
  change (a*(1+β))/(1+β)<lam ∧ lam<a*(1+β)+β ↔ _
  rw [hα,mul_div_cancel_right₀ _ (by positivity : (1+β)≠0)]

def rate (lam : ℝ) (c : Bool) : ℝ := if c then lam else 1
theorem rate_pos {lam : ℝ} (h : 1≤lam) (c : Bool) : 0<rate lam c := by
  cases c <;> simp [rate] <;> linarith
theorem rate_bounds {lam : ℝ} (h : 1≤lam) (c : Bool) : 1≤rate lam c ∧ rate lam c≤lam := by
  cases c <;> simp [rate,h]

/-- At frontier n the existing sides have indices 1,…,active n.
Stage n→n+1 births a side exactly if n≡0 mod 3. -/
def active (n : ℕ) : ℕ := (n+2)/3
theorem active_zero : active 0=0 := by decide
theorem active_mono {n m : ℕ} (h : n≤m) : active n≤active m := by unfold active; omega
theorem active_succ (n : ℕ) :
    active (n+1)=active n+(if n%3=0 then 1 else 0) := by
  unfold active
  split_ifs <;> omega
theorem active_test (r : ℕ) : active (3*r+2)=r+1 := by unfold active; omega
theorem active_birth (r : ℕ) : active (3*r+1)=r+1 := by unfold active; omega
theorem active_le (n : ℕ) : active n≤n := by unfold active; omega

/-- Each round r tests side testSide r, and every side is tested at
arbitrarily large rounds. Nat.pair supplies a simple explicit schedule. -/
def testSide (r : ℕ) : ℕ := (Nat.unpair r).1+1
theorem testSide_pos (r : ℕ) : 0<testSide r := by unfold testSide; omega
theorem testSide_le (r : ℕ) : testSide r≤active (3*r+2) := by
  rw [active_test]
  exact Nat.succ_le_succ (Nat.unpair_left_le r)
theorem test_late {i : ℕ} (hi : 0<i) (N : ℕ) :
    ∃ r, N≤3*r+1 ∧ testSide r=i := by
  let r := Nat.pair (i-1) N
  refine ⟨r,?_,?_⟩
  · have := Nat.right_le_pair (i-1) N
    dsimp [r]
    omega
  · change (Nat.unpair (Nat.pair (i-1) N)).1+1=i
    rw [Nat.unpair_pair]
    omega

#print axioms DH.interval_mem
#print axioms DH.test_late
end DH

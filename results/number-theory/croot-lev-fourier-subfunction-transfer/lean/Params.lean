import Spectrum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Real
namespace CrootLev
noncomputable section

/-- Even m gives n=2m+2≡2 mod4; choose n≥16√log p. -/
def chooseM (p : ℕ) : ℕ := 2*⌈4*Real.sqrt (Real.log p)⌉₊
def chooseN (p : ℕ) : ℕ := 2*chooseM p+2

theorem chooseM_even (p : ℕ) : Even (chooseM p) := ⟨⌈4*Real.sqrt (Real.log p)⌉₊,by unfold chooseM; omega⟩

theorem chooseN_bounds {p : ℕ} (hu : 1000000≤Real.log p) :
  16*Real.sqrt (Real.log p)≤(chooseN p:ℝ) ∧
  (chooseN p:ℝ)≤22*Real.sqrt (Real.log p) := by
  have hu0 : 0≤Real.log p:=by linarith
  have hs : 1≤Real.sqrt (Real.log p):=Real.le_sqrt_of_sq_le (by linarith)
  have H := Nat.le_ceil (4*Real.sqrt (Real.log p))
  have J := Nat.ceil_lt_add_one (show 0≤4*Real.sqrt (Real.log p) by positivity)
  unfold chooseN chooseM
  push_cast
  constructor <;> linarith

theorem chooseN_ge {p : ℕ} (hu : 1000000≤Real.log p) : 4≤chooseN p := by
  have hs : 1≤Real.sqrt (Real.log p):=Real.le_sqrt_of_sq_le (by linarith)
  have H:=(chooseN_bounds hu).1
  exact_mod_cast (show (4:ℝ)≤(chooseN p:ℝ) by linarith)

theorem chooseN_big {p : ℕ} (hp : 0<p) (hu : 1000000≤Real.log p) :
  1000*2^(2*chooseN p)*(chooseN p)^6≤p := by
  let n:=chooseN p
  let u:=Real.log p
  have hp' : 0<(p:ℝ):=by exact_mod_cast hp
  have hn : 0<n:=(by have H:=chooseN_ge hu; omega)
  have hn' : 0<(n:ℝ):=by exact_mod_cast hn
  have hs : (1000:ℝ)≤Real.sqrt u:=Real.le_sqrt_of_sq_le (by norm_num; exact hu)
  have hs2 : (Real.sqrt u)^2=u:=Real.sq_sqrt (by linarith)
  have Hn : (n:ℝ)≤22*Real.sqrt u := (chooseN_bounds hu).2
  have H1 : 1000+8*(n:ℝ)≤u:=by
    have H:=mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg u)
    nlinarith
  have HL1000 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000)
  have HL2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have HLn := Real.log_le_sub_one_of_pos hn'
  have Hlog : Real.log (1000*(2:ℝ)^(2*n)*(n:ℝ)^6)≤Real.log p := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    have H2:=mul_le_mul_of_nonneg_left (show Real.log 2≤1 by linarith) (show 0≤2*(n:ℝ) by positivity)
    change Real.log 1000 + (2*(n:ℝ))*Real.log 2+6*Real.log n≤u
    linarith
  exact_mod_cast ((Real.log_le_log_iff (by positivity) hp').mp Hlog)

theorem chooseN_close {p : ℕ} (hu : 1000000≤Real.log p) :
  (4/5:ℝ)^(chooseM p+1)<Real.exp (-Real.sqrt (Real.log p)) := by
  have hs : 0<Real.sqrt (Real.log p):=Real.sqrt_pos.mpr (by linarith)
  have Hn := (chooseN_bounds hu).1
  have Hlog : Real.log (4/5:ℝ)≤ -1/5 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/5)]
  have H : ((chooseM p:ℝ)+1)*Real.log (4/5:ℝ)≤ -((chooseN p:ℝ)/10) := by
    have J := mul_le_mul_of_nonneg_left Hlog (by positivity : 0≤(chooseM p:ℝ)+1)
    unfold chooseN
    push_cast
    linarith
  have H' : Real.log ((4/5:ℝ)^(chooseM p+1))< -Real.sqrt (Real.log p) := by
    rw [Real.log_pow]; push_cast
    linarith
  rw [←Real.exp_log (by positivity : 0<(4/5:ℝ)^(chooseM p+1)),Real.exp_lt_exp]
  exact H'

theorem log_log_ge_one {p : ℕ} (hu : 1000000≤Real.log p) : 1≤Real.log (Real.log p) := by
  have H : Real.exp 1≤Real.log p:=by linarith [Real.exp_one_lt_three]
  have H':=Real.log_le_log (Real.exp_pos _) H
  rwa [Real.log_exp] at H'

theorem chooseN_log_bound {p : ℕ} (hu : 1000000≤Real.log p) :
  4+2*Real.log ((chooseN p:ℝ)^6)≤280*Real.log (Real.log p) := by
  let u:=Real.log p
  let n:=chooseN p
  have hu0 : 0<u:=by linarith
  have hn : 0<(n:ℝ):=by exact_mod_cast (show 0<n from (by have := chooseN_ge hu; omega))
  have Hsqrt : Real.sqrt u≤u:=by
    have hs : 1≤Real.sqrt u:=Real.le_sqrt_of_sq_le (by linarith)
    have H:=Real.sq_sqrt hu0.le
    nlinarith [mul_nonneg (Real.sqrt_nonneg u) (sub_nonneg.mpr hs)]
  have Hn := (chooseN_bounds hu).2
  have Hn' : (n:ℝ)≤22*u:=Hn.trans (mul_le_mul_of_nonneg_left Hsqrt (by norm_num))
  have H := Real.log_le_log hn Hn'
  rw [Real.log_mul (by norm_num) hu0.ne'] at H
  have H22 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<22)
  have Hlog : 1≤Real.log u:=log_log_ge_one hu
  change 4+2*Real.log ((n:ℝ)^6)≤280*Real.log u
  rw [Real.log_pow]
  norm_num
  have Hnlog : Real.log n≤23*Real.log u:=by linarith
  linarith

theorem chooseN_sq_bound {p : ℕ} (hu : 1000000≤Real.log p) :
  (chooseN p:ℝ)^2≤484*Real.log p := by
  have H := (chooseN_bounds hu).2
  have h0 : 0≤(chooseN p:ℝ):=by positivity
  have H2 := Real.sq_sqrt (by linarith : 0≤Real.log p)
  nlinarith [mul_nonneg (sub_nonneg.mpr H) (show 0≤22*Real.sqrt (Real.log p)+(chooseN p:ℝ) by positivity)]

/-- A fixed cutoff sufficient to get all real-log estimates, not an experiment. -/
theorem exists_log_cutoff : ∃ P : ℕ, ∀ p≥P, 1000000≤Real.log p := by
  use ⌈Real.exp 1000000⌉₊
  intro p hp
  have H := (Nat.le_ceil (Real.exp 1000000)).trans (show (⌈Real.exp 1000000⌉₊:ℝ)≤p by exact_mod_cast hp)
  have Hlog:=Real.log_le_log (Real.exp_pos _) H
  rwa [Real.log_exp] at Hlog

end
end CrootLev

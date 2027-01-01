import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
namespace PDG

/-- Genuine real logarithms, defined directly from the natural logarithm. -/
noncomputable def logBase (b:ℕ) (x:ℝ):ℝ:=Real.log x/Real.log (b:ℝ)
noncomputable def iterLog (k n:ℕ):ℝ:=logBase k (logBase 2 (n:ℝ))
noncomputable def upperIndex (k n:ℕ):ℕ:=⌈iterLog k n⌉₊

lemma logBase_le_nat_iff {b:ℕ} (hb:2≤b) {x:ℝ} (hx:0<x) (r:ℕ):
    logBase b x≤(r:ℝ) ↔ x≤(b:ℝ)^r:=by
  have B:(1:ℝ)<b:=by exact_mod_cast (show 1<b by omega)
  unfold logBase
  rw [div_le_iff₀ (Real.log_pos B),←Real.log_pow]
  exact Real.log_le_log_iff hx (by positivity)

lemma logBase_lt_nat_iff {b:ℕ} (hb:2≤b) {x:ℝ} (hx:0<x) (r:ℕ):
    logBase b x<(r:ℝ) ↔ x<(b:ℝ)^r:=by
  have B:(1:ℝ)<b:=by exact_mod_cast (show 1<b by omega)
  unfold logBase
  rw [div_lt_iff₀ (Real.log_pos B),←Real.log_pow]
  exact Real.log_lt_log_iff hx (by positivity)

lemma inner_gt_one {n:ℕ} (hn:3≤n):1<logBase 2 (n:ℝ):=by
  have E:(2:ℝ)<n:=by exact_mod_cast (show 2<n by omega)
  unfold logBase
  apply (lt_div_iff₀ (Real.log_pos (by norm_num))).mpr
  simpa using Real.log_lt_log (by norm_num:0<(2:ℝ)) E

lemma iterLog_pos {k n:ℕ} (hk:2≤k) (hn:3≤n): 0 < iterLog k n := by
  unfold iterLog logBase
  apply div_pos
  · apply Real.log_pos
    exact inner_gt_one hn
  · exact Real.log_pos (by exact_mod_cast (show 1<k by omega))

/-- Ceiling of the real iterated logarithm gives exactly a valid integer
power threshold, with r>0 in the required range. -/
theorem upper_index {k n:ℕ} (hk:2≤k) (hn:3≤n):
    0<upperIndex k n ∧ n≤2^(k^(upperIndex k n)):=by
  let r:=upperIndex k n
  have L:0<logBase 2 (n:ℝ):=lt_trans (by norm_num) (inner_gt_one hn)
  have P:0<(n:ℝ):=by positivity
  have hr:1≤r:=Nat.one_le_ceil_iff.mpr (iterLog_pos hk hn)
  have Z:logBase k (logBase 2 (n:ℝ))≤(r:ℝ):=Nat.le_ceil _
  have H:logBase 2 (n:ℝ)≤(k^r:ℕ):=by
    simpa [Nat.cast_pow] using (logBase_le_nat_iff hk L r).mp Z
  have E: (n:ℝ)≤(2:ℝ)^(k^r):=(logBase_le_nat_iff (by decide:2≤2) P (k^r)).mp H
  exact ⟨by omega,by exact_mod_cast E⟩

lemma sufficiently_large {k n:ℕ} (hk:2≤k) (hn:2^(k^6)≤n):
    k≤n∧3≤n:=by
  have K:k≤k^6:=by simpa using Nat.pow_le_pow_right (show 0<k by omega) (by decide:1≤6)
  have P:k≤2^k:=Nat.lt_two_pow_self.le
  have Q:2^k≤2^(k^6):=Nat.pow_le_pow_right (by decide) K
  have J:4≤2^(k^6):=by
    exact Nat.pow_le_pow_right (by decide:0<2) (hk.trans K)
  exact ⟨P.trans (Q.trans hn),by omega⟩

/-- The selected height works for every fixed k≥2 (indeed a uniform gap
3 once n≥2^(k^6)); this includes exactly the old binary threshold. -/
theorem lower_index {k n:ℕ} (hk:2≤k) (hn:2^(k^6)≤n):
    ∃ h:ℕ,3≤h ∧ 2^(k^(h+3))≤n ∧ iterLog k n-3 < ((h+1:ℕ):ℝ):=by
  obtain ⟨hkn,h3n⟩:=sufficiently_large hk hn
  let L:=Nat.log 2 n
  let H:=Nat.log k L
  let h:=H-3
  have P:k^6≤L:=Nat.le_log_of_pow_le (by decide) hn
  have H6:6≤H:=Nat.le_log_of_pow_le (by omega) P
  have Lpos:0<L:=lt_of_lt_of_le (Nat.pow_pos (by omega)) P
  have npos:0<n:=by omega
  have E:h+3=H:=by dsimp [h];omega
  have B:k^H≤L:=Nat.pow_log_le_self k (by omega)
  have N:2^L≤n:=Nat.pow_log_le_self 2 npos.ne'
  have D:2^(k^(h+3))≤n:=by
    rw [E]
    exact (Nat.pow_le_pow_right (by decide) B).trans N
  have Llim:n<2^(L+1):=Nat.lt_pow_succ_log_self (by decide) _
  have Zlim:L<k^(H+1):=Nat.lt_pow_succ_log_self (by omega) _
  have T:logBase 2 (n:ℝ)<((L+1:ℕ):ℝ):=
    (logBase_lt_nat_iff (by decide:2≤2) (by positivity) (L+1)).mpr (by exact_mod_cast Llim)
  have Z:logBase 2 (n:ℝ)<(k:ℝ)^(H+1):=T.trans_le (by exact_mod_cast (show L+1≤k^(H+1) by omega))
  have J:iterLog k n<((H+1:ℕ):ℝ):=
    (logBase_lt_nat_iff hk (lt_trans (by norm_num) (inner_gt_one h3n)) (H+1)).mpr Z
  have E':((H:ℕ):ℝ)=(h:ℝ)+3:=by exact_mod_cast E.symm
  push_cast at J ⊢
  refine ⟨h,by dsimp [h];omega,D,?_⟩
  push_cast
  linarith

end PDG

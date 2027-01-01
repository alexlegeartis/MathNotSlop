import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
open Real Filter Topology
namespace SP
lemma strict_fractions {a b c t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b < c)
    (h : 0 < (1-t)*log a+t*log c-log b) :
    ∃ p q r : ℝ, 0 < p ∧ p < a ∧ b < q ∧ q < r ∧ r < c ∧
      0 < (1-t)*log p+t*log r-log q := by
  have hb := ha.trans_le hab
  have hc := hb.trans hbc
  let f := fun x : ℝ => (1-t)*log (a-x)+t*log (c-x)-log (b+x)
  have hf : ContinuousAt f 0 := by
    unfold f
    have A : ContinuousAt (fun x : ℝ => a-x) 0 := continuousAt_const.sub continuousAt_id
    have B : ContinuousAt (fun x : ℝ => b+x) 0 := continuousAt_const.add continuousAt_id
    have C : ContinuousAt (fun x : ℝ => c-x) 0 := continuousAt_const.sub continuousAt_id
    exact ((continuousAt_const.mul (A.log (by simpa using ha.ne'))).add
      (continuousAt_const.mul (C.log (by simpa using hc.ne')))).sub (B.log (by simpa using hb.ne'))
  have h0 : 0 < f 0 := by simpa [f] using h
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < f x ∧ x < a ∧ x < (c-b)/2 :=
    ((hf.eventually (lt_mem_nhds h0)).and
      ((show ∀ᶠ x in 𝓝 (0:ℝ), x < a from gt_mem_nhds ha).and (gt_mem_nhds (by linarith : 0 < (c-b)/2)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hx, hfx, hxa, hxb⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and hh).exists
  change 0 < x at hx
  exact ⟨a-x,b+x,c-x,by linarith,by linarith,by linarith,by linarith,by linarith,hfx⟩
end SP

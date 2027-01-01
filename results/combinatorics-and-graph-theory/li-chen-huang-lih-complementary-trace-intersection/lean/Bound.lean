import Opt
namespace Trace
lemma largeBoundScalar {N A G H Q Z L : ℝ} (ha : 0 < A) (hg : 0 < G)
    (hq : 0 ≤ Q) (hqa : Q ≤ A) (hz : 0 ≤ Z) (hzq : Q+Z ≤ N)
    (hex : (N/A-1)*Q ≤ Z) (hl : L ≤ N*H+(G-H)*Q-H*Z) :
    L ≤ max (N*H) (A*G) := by
  by_contra! h
  have hm := optTotals ha hg hq hqa hz hzq hex hl h.le
  have hm' := optTotals ha hg hq hqa hz hzq hex (h.le.trans hl) (le_refl _)
  exact h.ne (hm'.1.trans hm.1.symm)
end Trace

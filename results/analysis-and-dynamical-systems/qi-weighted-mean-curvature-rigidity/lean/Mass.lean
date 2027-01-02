import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set Filter Topology
namespace QiScalar
theorem trap_mass {S : Set ℝ} {z F P : ℝ → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → 2*(F y-F x)=(P y-P x)*(z x+z y))
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : P a < P b) :
    ∃ m c : ℝ, ∀ x ∈ S, z x = m*P x+c := by
  have ht : ∀ x ∈ S, ∀ y ∈ S, 2*(F y-F x)=(P y-P x)*(z x+z y) := by
    intro x hx y hy
    rcases lt_trichotomy x y with l|rfl|l
    · exact h x hx y hy l
    · simp
    · linear_combination -1 * h y hy x hx l
  refine ⟨(z b-z a)/(P b-P a),z a-(z b-z a)/(P b-P a)*P a,?_⟩
  intro x hx
  have hn := sub_ne_zero.mpr hab.ne'
  field_simp
  linear_combination ht a ha b hb - ht a ha x hx - ht x hx b hb
end QiScalar
namespace QiScalar
lemma mass_pos {P : ℝ → ℝ} {x y p : ℝ} (h : x < y)
    (hm : MonotoneOn P (Icc x y)) (hd : HasDerivAt P p x) (hp : 0 < p) : P x < P y := by
  have hs := hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hp)
  obtain ⟨t,ht,ht0,ht1⟩ := (hs.and
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (show ∀ᶠ t : ℝ in 𝓝[>] 0, t < y-x from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr h))))).exists
  change 0 < t at ht0
  change t < y-x at ht1
  rw [smul_eq_mul] at ht
  have he : 0 < P (x+t) - P x := pos_of_mul_pos_right ht (inv_nonneg.mpr ht0.le)
  exact (sub_pos.mp he).trans_le (hm (show x+t ∈ Icc x y from ⟨by linarith, by linarith⟩)
    (right_mem_Icc.mpr h.le) (by linarith))
end QiScalar

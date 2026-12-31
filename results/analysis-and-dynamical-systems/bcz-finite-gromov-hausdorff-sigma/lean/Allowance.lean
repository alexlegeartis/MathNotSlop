import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
open Metric
namespace Allowance
variable {X I : Type} [MetricSpace X]
theorem exists_time (U : I → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ t : X → ℝ, Continuous t ∧ ∀ x, 0 < t x ∧ t x ≤ 1/2 ∧
      ∃ i, ball x (3*t x) ⊆ U i := by
  let S := fun x : X => {r : ℝ | r ≤ 1 ∧ ∃ i, ball x r ⊆ U i}
  let R := fun x => sSup (S x)
  have bd (x : X) : BddAbove (S x) := ⟨1,fun _ h => h.1⟩
  have pos (x : X) : ∃ r ∈ S x, 0 < r := by
    obtain ⟨i,h⟩ := hc x
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (ho i) x h
    exact ⟨min r 1, ⟨min_le_right _ _, i, (ball_subset_ball (min_le_left _ _)).trans hs⟩,
      lt_min hr one_pos⟩
  have ne (x : X) : (S x).Nonempty := (pos x).imp fun _ h => h.1
  have step (x y : X) : R x ≤ R y + dist x y := by
    apply csSup_le (ne x)
    rintro r ⟨hr,i,hi⟩
    apply sub_le_iff_le_add.mp
    apply le_csSup (bd y)
    refine ⟨(sub_le_self _ dist_nonneg).trans hr, i, ?_⟩
    intro z hz
    apply hi
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z y x, dist_comm x y]
  have hR : Continuous R := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    constructor <;> linarith [step x y, step y x, dist_comm x y]
  have hT : Continuous (fun x : X=>R x/10) := by
    apply LipschitzWith.continuous (K:=1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul,← sub_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<10)).mpr
    have H : |R x-R y|≤dist x y := abs_le.mpr ⟨by linarith [step y x,dist_comm x y],by linarith [step x y]⟩
    linarith [dist_nonneg (x:=x) (y:=y)]
  refine ⟨fun x => R x / 10, hT, fun x => ?_⟩
  obtain ⟨r,hr,hr'⟩ := pos x
  have hp : 0 < R x := hr'.trans_le (le_csSup (bd x) hr)
  have hu : R x ≤ 1 := csSup_le (ne x) (fun _ h => h.1)
  refine ⟨by linarith, by linarith, ?_⟩
  obtain ⟨a,⟨_,i,hi⟩,ha⟩ := exists_lt_of_lt_csSup (ne x)
    (show 3*(R x/10) < R x by linarith)
  exact ⟨i,(ball_subset_ball ha.le).trans hi⟩
end Allowance

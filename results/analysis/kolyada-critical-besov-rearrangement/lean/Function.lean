import Stair
open MeasureTheory Set Finset Filter
open scoped ENNReal NNReal BigOperators Topology
namespace Kolyada
noncomputable section

def f (x : ℝ) : ℝ := 2-∑' j, loss j x
def height (j : ℕ) : ℝ := 2-∑ i ∈ range j, drop i
def middle (j : ℕ) : ℝ := height j-drop j/2

theorem a_summable : Summable a := dy_summable
theorem a_sum (j : ℕ) : (∑ i ∈ range j, a i) ≤ 2 := dy_sum_le j
theorem small_summable : Summable (fun j => a j/8) := a_summable.div_const 8
theorem drop_summable : Summable drop :=
  Summable.of_nonneg_of_le (fun j => (drop_pos j).le) drop_le small_summable
theorem loss_summable (x : ℝ) : Summable (fun j => loss j x) :=
  Summable.of_nonneg_of_le (fun j => (loss_bounds j x).1) (fun j => (loss_bounds j x).2) drop_summable

theorem f_bounds (x : ℝ) : 7/4 ≤ f x ∧ f x ≤ 2 := by
  have h0 : 0 ≤ ∑' j, loss j x := tsum_nonneg (fun j => (loss_bounds j x).1)
  have hsum : (∑' j, loss j x) ≤ ∑' j, a j/8 :=
    Summable.tsum_mono (loss_summable x) small_summable (fun j => (loss_bounds j x).2.trans (drop_le j))
  rw [tsum_div_const,show (∑' j, a j)=2 from dy_tsum] at hsum
  unfold f
  constructor <;> linarith

theorem f_pos (x : ℝ) : 0 < f x := by linarith [(f_bounds x).1]

theorem f_cont : Continuous f := by
  unfold f
  refine continuous_const.sub (continuous_tsum loss_cont drop_summable ?_)
  intro j x
  rw [Real.norm_eq_abs,abs_of_nonneg (loss_bounds j x).1]
  exact (loss_bounds j x).2

theorem height_succ (j : ℕ) : height (j+1)=height j-drop j := by unfold height; rw [sum_range_succ]; ring

theorem f_on {j : ℕ} {x : ℝ} (hl : start j ≤ x) (hu : x ≤ start (j+1)) :
    f x=height j-loss j x := by
  unfold f height
  rw [tsum_eq_sum (s:=range (j+1)) (fun i hi => loss_left (hu.trans (start_mono (by simpa using hi)))),
    sum_range_succ]
  have hprior : (∑ i ∈ range j, loss i x) = ∑ i ∈ range j, drop i := by
    apply sum_congr rfl
    intro i hi
    exact loss_right ((start_mono (by have := mem_range.mp hi; omega)).trans hl)
  rw [hprior]
  ring

theorem f_before {j : ℕ} {x : ℝ} (hx : x ≤ start j) : height j ≤ f x := by
  unfold f height
  rw [tsum_eq_sum (s:=range j) (fun i hi => loss_left (hx.trans (start_mono (by simpa using hi))))]
  have hh : (∑ i ∈ range j, loss i x) ≤ ∑ i ∈ range j, drop i :=
    sum_le_sum (fun i _ => (loss_bounds i x).2)
  linarith

theorem f_after {j : ℕ} {x : ℝ} (hx : start (j+1) ≤ x) : f x ≤ height (j+1) := by
  unfold f height
  have hsum : (∑ i ∈ range (j+1), loss i x) ≤ ∑' i, loss i x :=
    (loss_summable x).sum_le_tsum _ (fun i _ => (loss_bounds i x).1)
  have hprior : (∑ i ∈ range (j+1), loss i x) = ∑ i ∈ range (j+1), drop i := by
    apply sum_congr rfl
    intro i hi
    exact loss_right ((start_mono (by have := mem_range.mp hi; omega)).trans hx)
  rw [hprior] at hsum
  linarith

theorem f_on_connector {j : ℕ} {x : ℝ} (hl : start j ≤ x) (hu : x ≤ start j+6*r j) :
    f x = height j-connector j x := by
  rw [f_on hl (by rw [start_succ]; linarith [r_pos j])]
  unfold loss
  rw [bump_left hu,sub_zero]

theorem f_on_bump_le {j : ℕ} {x : ℝ} (hl : start j+6*r j ≤ x) (hu : x ≤ start (j+1)) :
    f x ≤ middle j := by
  rw [f_on (by linarith [r_pos j]) hu]
  unfold loss middle
  rw [connector_right hl]
  linarith [(bump_bounds j x).2]

theorem f_plateau {j : ℕ} {x : ℝ} (hl : start j+12*r j ≤ x) (hu : x ≤ start j+15*r j) :
    f x=middle j := by
  rw [f_on (by linarith [r_pos j]) (by rw [start_succ]; linarith [r_pos j])]
  unfold loss middle
  rw [connector_right (by linarith [r_pos j]),bump_top hl hu]
  ring

theorem f_partial_limit (x : ℝ) : Tendsto (fun n => 2-∑ i ∈ range n, loss i x) atTop (𝓝 (f x)) := by
  unfold f
  exact tendsto_const_nhds.sub (loss_summable x).hasSum.tendsto_sum_nat
end
end Kolyada

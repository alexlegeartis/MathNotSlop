import Atomic
import Mathlib.Analysis.SpecificLimits.Basic
open Filter Finset
open scoped BigOperators Topology
namespace Kolyada
noncomputable section

def dy (n : ℕ) : ℝ := (1/2)^n

theorem dy_pos (n : ℕ) : 0 < dy n := by unfold dy; positivity
theorem dy_le_one (n : ℕ) : dy n ≤ 1 := by unfold dy; exact pow_le_one₀ (by norm_num) (by norm_num)
theorem dy_add (i j : ℕ) : dy (i+j)=dy i*dy j := by simp [dy,pow_add]
theorem dy_succ (i : ℕ) : dy (i+1)=dy i/2 := by rw [dy_add]; norm_num [dy]; ring
theorem dy_mono {i j : ℕ} (h : i ≤ j) : dy j ≤ dy i := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [dy_add]
  exact mul_le_of_le_one_right (dy_pos i).le (dy_le_one l)
theorem dy_sum_le (m : ℕ) : (∑ i ∈ range m, dy i) ≤ 2 := sum_geometric_two_le m
theorem dy_summable : Summable dy := summable_geometric_two
theorem dy_tsum : (∑' i, dy i)=2 := tsum_geometric_two

theorem dy_power (i : ℕ) (β : ℝ) : (dy i)^β = ((1/2:ℝ)^β)^i := by
  unfold dy
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2), mul_comm,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2), Real.rpow_natCast]

theorem sum_geom_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    (∑ i ∈ range m, ρ^i) ≤ (1-ρ)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hρ hρ1]
  exact (summable_geometric_of_lt_one hρ hρ1).sum_le_tsum _ (fun i _ => pow_nonneg hρ _)

def geoConst (β : ℝ) : ℝ := (1 - (1/2:ℝ)^β)⁻¹ + 2
theorem geoConst_pos {β : ℝ} (hb : 0 < β) : 0 < geoConst β := by
  have h := Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1) hb
  unfold geoConst
  positivity

theorem sum_weight {β h r : ℝ} (hb : 0 < β) (hh : 0 < h) (hr : 0 < r) (m : ℕ) :
    (∑ i ∈ range m, weight β h (r*dy i)) ≤ geoConst β := by
  have hlim : Tendsto (fun n => r*dy n) atTop (𝓝 0) := by
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1))
    simpa [dy] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => r) atTop (𝓝 r)).mul H
  have he : ∃ n : ℕ, r*dy n ≤ h := by
    obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hh)).exists
    exact ⟨n,hn.le⟩
  let N := Nat.find he
  have hN : r*dy N ≤ h := Nat.find_spec he
  have hbefore : ∀ i < N, h < r*dy i := by
    intro i hi
    exact lt_of_not_ge (Nat.find_min he hi)
  have ht : ∀ i : ℕ, weight β h (r*dy (N+i)) ≤ dy i := by
    intro i
    refine (min_le_left _ _).trans ?_
    rw [dy_add]
    apply (div_le_iff₀ hh).2
    simpa [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_right hN (dy_pos i).le
  have hearly : ∀ i ∈ range N, weight β h (r*dy (N-1-i)) ≤ ((1/2:ℝ)^β)^i := by
    intro i hi
    have hi' : i < N := mem_range.mp hi
    have e : N-1-i+i = N-1 := by omega
    have hn' := hbefore (N-1) (by omega)
    rw [← e,dy_add] at hn'
    have hpos : 0 < r*dy (N-1-i) := mul_pos hr (dy_pos _)
    have hrat : h/(r*dy (N-1-i)) ≤ dy i := by
      apply (div_le_iff₀ hpos).2
      linarith only [hn', show r*(dy (N-1-i)*dy i)=dy i*(r*dy (N-1-i)) by ring]
    refine (min_le_right _ _).trans ?_
    rw [← dy_power i β]
    exact Real.rpow_le_rpow (by positivity) hrat hb.le
  have hρ0 := Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) β
  have hρ1 := Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1) hb
  have hsum : (∑ i ∈ range N, weight β h (r*dy i)) ≤ (1-(1/2:ℝ)^β)⁻¹ := by
    rw [← sum_range_reflect (fun i => weight β h (r*dy i)) N]
    exact (sum_le_sum hearly).trans (sum_geom_bound hρ0 hρ1 N)
  have hsum2 : (∑ i ∈ range m, weight β h (r*dy (N+i))) ≤ 2 :=
    (sum_le_sum (fun i _ => ht i)).trans (dy_sum_le m)
  calc
    _ ≤ ∑ i ∈ range (N+m), weight β h (r*dy i) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => weight_nonneg hh (mul_pos hr (dy_pos _)))
    _ = (∑ i ∈ range N, weight β h (r*dy i)) + ∑ i ∈ range m, weight β h (r*dy (N+i)) := by
      rw [sum_range_add]
    _ ≤ _ := add_le_add hsum hsum2

end
end Kolyada

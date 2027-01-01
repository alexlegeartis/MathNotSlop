import Base
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Filter Topology Set
namespace SP
noncomputable section

def logRank (j : ℕ) : ℝ := Real.log j
def err (x : ℕ → ℝ) (j : ℕ) := logRank j-x j

lemma err_bound {x : ℕ → ℝ} (h : Tendsto (err x) atTop (𝓝 0)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ j, |err x j| ≤ K := by
  have H := h.abs.bddAbove_range
  rcases H with ⟨K,hK⟩
  exact ⟨max 1 K, le_max_left .., fun j => (hK (mem_range_self j)).trans (le_max_right ..)⟩

lemma late_gap {x : ℕ → ℝ} (hx : ∀ i j, 0 < i → i < j → x i < x j)
    (he : Tendsto (err x) atTop (𝓝 0)) {K δ η : ℝ}
    (hK : 1 ≤ K) (hb : ∀ j, |err x j| ≤ K) (hδ : 0 < δ) (hd : δ ≤ 1) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ i j k : ℕ, 0 < i → i < j → j < k → k ≤ n → δ*(n:ℝ) ≤ j →
      chord x logRank i j k ≤ 3*η := by
  have hAbs : Tendsto (fun n => |err x n|) atTop (𝓝 0) := by simpa using he.abs
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hAbs.eventually (gt_mem_nhds hη))
  have C : 0 ≤ Real.log (1/δ) + 2*K := by
    have H := Real.log_nonneg ((one_le_div hδ).2 hd)
    linarith
  let D := (Real.log (1/δ) + 2*K)*K/η
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hlog.eventually (eventually_gt_atTop (x (N+1)+K+D)))
  have ht : Tendsto (fun n : ℕ => δ*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hδ
  filter_upwards [ht.eventually (eventually_ge_atTop ((max (N+1) J : ℕ):ℝ))] with n hn
  intro i j k hi hij hjk hk hdj
  have hNtop : N+1 ≤ j := by exact_mod_cast (show ((N+1:ℕ):ℝ) ≤ j from (by exact_mod_cast le_max_left (N+1) J : ((N+1:ℕ):ℝ) ≤ ((max (N+1) J:ℕ):ℝ)).trans (hn.trans hdj))
  have hJtop : J ≤ j := by exact_mod_cast (show (J:ℝ) ≤ j from (by exact_mod_cast le_max_right (N+1) J : (J:ℝ) ≤ ((max (N+1) J:ℕ):ℝ)).trans (hn.trans hdj))
  have ej := abs_lt.mp (hN j (by omega))
  have ek := abs_lt.mp (hN k (by omega))
  have hfr := frac_bounds hx hi hij hjk
  rw [chord_sub_self hx hi hij hjk]
  change (1-frac x i j k)*err x i + frac x i j k*err x k - err x j ≤ _
  have small : (1-frac x i j k)*err x i ≤ η := by
    by_cases h : N ≤ i
    · have h' := (abs_lt.mp (hN i h)).2.le
      calc (1-frac x i j k)*err x i ≤ (1-frac x i j k)*η := mul_le_mul_of_nonneg_left h' (by linarith)
        _ ≤ η := by nlinarith [mul_nonneg hfr.1 hη.le]
    · have hix : x i ≤ x (N+1) := (hx i (N+1) hi (by omega)).le
      have hjx : x (N+1)+D < x j := by
        have L := hJ j hJtop
        have E := (abs_le.mp (hb j)).2
        unfold err logRank at E
        linarith
      have den : D < x k-x i := by
        have H := hx j k (by omega) hjk
        linarith
      have dp : 0 < x k - x i := hD.trans_lt den
      have jp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
      have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hratio : (k:ℝ)/(j:ℝ) ≤ 1/δ := by
        apply (div_le_div_iff₀ jp hδ).2
        have H := mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ n by exact_mod_cast hk) hδ.le
        linarith
      have hlogdiff : Real.log k - Real.log j ≤ Real.log (1/δ) := by
        rw [← Real.log_div kp.ne' jp.ne']
        exact Real.log_le_log (div_pos kp jp) hratio
      have hnum : x k-x j ≤ Real.log (1/δ)+2*K := by
        have A := (abs_le.mp (hb k)).1; have B := (abs_le.mp (hb j)).2
        unfold err logRank at A B; linarith
      have frac' : 1-frac x i j k = (x k-x j)/(x k-x i) := by
        unfold frac; field_simp; ring
      rw [frac']
      calc ((x k-x j)/(x k-x i))*err x i ≤ ((x k-x j)/(x k-x i))*K :=
            mul_le_mul_of_nonneg_left (abs_le.mp (hb i)).2 (div_nonneg (by linarith [hx j k (by omega) hjk]) dp.le)
        _ ≤ η := by
          rw [div_mul_eq_mul_div, div_le_iff₀ dp]
          have A := mul_le_mul_of_nonneg_right hnum (show 0 ≤ K by linarith)
          have B := mul_le_mul_of_nonneg_left den.le hη.le
          have E : η*D = (Real.log (1/δ)+2*K)*K := by dsimp [D]; field_simp
          linarith
  have big : frac x i j k * err x k ≤ η := by
    calc frac x i j k * err x k ≤ frac x i j k * η :=
          mul_le_mul_of_nonneg_left ek.2.le hfr.1
      _ ≤ 1*η := mul_le_mul_of_nonneg_right hfr.2 hη.le
      _ = η := one_mul _
  linarith

lemma weighted_zero {x : ℕ → ℝ} (hx : ∀ i j, 0 < i → i < j → x i < x j)
    (he : Tendsto (err x) atTop (𝓝 0)) {w : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hw : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ w u ∧ w u ≤ M)
    (hc : ContinuousAt w 0) (h0 : w 0 = 0) :
    Tendsto (fun n : ℕ => stat n x logRank (fun j => w ((j:ℝ)/n))) atTop (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := err_bound he
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε/(4*(M+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hεK : 0 < ε/(4*K) := by positivity
  obtain ⟨d,hd,hδ⟩ := Metric.continuousAt_iff.mp hc _ hεK
  let δ := min (d/2) 1
  have δp : 0 < δ := lt_min (by positivity) (by norm_num)
  have δl : δ ≤ 1 := min_le_right ..
  filter_upwards [late_gap hx he hK hb δp δl hη, eventually_ge_atTop 1] with n hl hn
  have H : stat n x logRank (fun j => w ((j:ℝ)/n)) ≤ 3*ε/4 := by
    apply stat_le (by positivity)
    intro i j k hi hij hjk hk
    have jn : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
    have np : 0 < (n:ℝ) := by positivity
    have u : (j:ℝ)/n ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one np).2 jn⟩
    have wn := hw _ u
    by_cases hj : (j:ℝ) ≤ δ*n
    · have hdj : dist ((j:ℝ)/n) 0 < d := by
        rw [Real.dist_eq,sub_zero,abs_of_nonneg u.1]
        exact ((div_le_iff₀ np).2 hj).trans_lt ((min_le_left _ _).trans_lt (by linarith))
      have A := hδ hdj
      rw [h0,Real.dist_eq,sub_zero,abs_of_nonneg wn.1] at A
      calc w ((j:ℝ)/n)*chord x logRank i j k ≤ w ((j:ℝ)/n)*(2*K) :=
              mul_le_mul_of_nonneg_left (chord_error hx hi hij hjk (by linarith) (fun l _ => hb l)) wn.1
        _ ≤ (ε/(4*K))*(2*K) := mul_le_mul_of_nonneg_right A.le (by positivity)
        _ ≤ _ := by
          have E : ε/(4*K)*(2*K) = ε/2 := by field_simp <;> norm_num
          linarith
    · calc w ((j:ℝ)/n)*chord x logRank i j k ≤ w ((j:ℝ)/n)*(3*η) :=
              mul_le_mul_of_nonneg_left (hl i j k hi hij hjk hk (le_of_not_ge hj)) wn.1
        _ ≤ M*(3*η) := mul_le_mul_of_nonneg_right wn.2 (by positivity)
        _ ≤ _ := by
          dsimp [η]
          -- positive denominator, comparison M/(M+1) ≤ 1
          have H' : M*(3*(ε/(4*(M+1)))) ≤ 3*ε/4 := by
            have hm : M+1 ≠ 0 := by positivity
            rw [show M*(3*(ε/(4*(M+1)))) = (3*ε/4)*M/(M+1) by field_simp <;> ring]
            exact (div_le_iff₀ (by positivity : 0 < M+1)).2 (by nlinarith)
          linarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (stat_nonneg ..)]
  linarith
end
end SP

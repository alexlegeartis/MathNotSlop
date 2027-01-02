import Asymptotic
import Gauge

noncomputable section
open Real
namespace KNS
theorem all_coin_asymptotic (SP : NondegenerateOscillation) (C : Coin)
    (hr : 0<‖C.C 0 0‖) (hr1 : ‖C.C 0 0‖<1) :
    let r := ‖C.C 0 0‖
    let s := Real.sqrt (1-r^2)
    ∃ K>0,∀ n : ℕ,1≤n →
    |A C n-((1-s)*(n:ℝ)-s/2)|≤K/Real.sqrt n ∧
    |B C n-((1-s)*(n:ℝ)+s/2)|≤K/Real.sqrt n := by
  dsimp only
  let r := ‖C.C 0 0‖
  let s := Real.sqrt (1-r^2)
  change 0<r at hr
  change r<1 at hr1
  have hp : 0<1-r^2 := by nlinarith
  have hs : 0<s := Real.sqrt_pos.2 hp
  have h : r^2+s^2=1 := by dsimp [s]; rw [Real.sq_sqrt hp.le]; ring
  obtain ⟨KA,hKA,hA⟩ := A_asymptotic SP r s hs h hr hr1
  obtain ⟨KB,hKB,hB⟩ := B_asymptotic SP r s hs h hr hr1
  refine ⟨max KA KB,hKA.trans_le (le_max_left _ _),?_⟩
  intro n hn
  obtain ⟨ha,hb⟩ := gauge_AB C r s h hr hs rfl rfl n
  rw [ha,hb]
  exact ⟨(hA n hn).trans (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)),
    (hB n hn).trans (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))⟩
end KNS

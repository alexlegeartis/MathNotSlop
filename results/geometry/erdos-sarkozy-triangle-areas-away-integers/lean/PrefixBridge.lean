import Infinite
import Prefix
namespace TriangleArea
open Filter Real
lemma log_witness {e : ℝ} (he : e < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℝ in atTop, ∃ n : ℕ, Witness e N n ∧ c*log N ≤ n := by
  obtain ⟨b,hb,h⟩ := choose_even he
  let B := 2*(b:ℝ)
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hB : 4 ≤ B := by unfold B; linarith
  have h1 : 1 < B := by linarith
  have hl := Real.log_pos h1
  refine ⟨1/(4*log B),by positivity,?_⟩
  filter_upwards [AreaScale.prefix_log hB] with N hN
  obtain ⟨n,hn,hs⟩ := hN
  refine ⟨n,⟨fun i => P B i.val,(P_injective h1).comp Fin.val_injective,?_,?_⟩,?_⟩
  · intro i
    apply (radius_le _).trans
    change |B^(i.val+1)| + |Y B i.val| ≤ N
    rw [abs_of_pos (by positivity : 0 < B^(i.val+1)),abs_of_nonneg (Y_nonneg (by linarith) _)]
    have hy := Y_bound h1 i.val
    have ht : 1/(B-1) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact (add_le_add (pow_le_pow_right₀ h1.le (Nat.succ_le_succ i.isLt.le)) (hy.le.trans ht)).trans hn
  · intro i j k hij hjk hki
    exact infinite_good b hb e h i.val j.val k.val
      (fun x => hij (Fin.ext x)) (fun x => hjk (Fin.ext x)) (fun x => hki (Fin.ext x))
  · rw [one_div,inv_mul_eq_div]
    exact hs
end TriangleArea

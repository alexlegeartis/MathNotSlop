import RingGeometry
namespace OSP.Erdos660
open scoped BigOperators

noncomputable def lowerArcList (m : ℕ) (C A : ℝ) : Finset ℝ :=
  (Finset.range (m/2)).image (fun j : ℕ => C-A*Real.cos (2*Real.pi*(↑j+1)/↑m))

theorem lowerArcList_card (m : ℕ) (C A : ℝ) (hm : 0<m) (ha : A≠0) :
    (lowerArcList m C A).card=m/2 := by
  classical
  unfold lowerArcList
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro j hj k hk he
  have Hm : 0<(m:ℝ) := by exact_mod_cast hm
  have HB (n : ℕ) (hn : n∈Finset.range (m/2)) :
      2*((n:ℝ)+1)≤m := by
    have HN : 2*(n+1)≤m := by have H := Finset.mem_range.mp hn; omega
    exact_mod_cast HN
  have HM (n : ℕ) (hn : n∈Finset.range (m/2)) :
      2*Real.pi*((n:ℝ)+1)/↑m ∈ Set.Icc (0:ℝ) Real.pi := by
    refine ⟨by positivity, (div_le_iff₀ Hm).2 ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right (HB n hn) Real.pi_pos.le]
  have h0 := mul_left_cancel₀ ha ((sub_right_inj).mp he)
  have heq := Real.strictAntiOn_cos.injOn (HM j hj) (HM k hk) h0
  have hfac : 2*Real.pi≠0 := by positivity
  have h' : (j:ℝ) = k := by
    have h₁ := (div_left_inj' (ne_of_gt Hm)).mp heq
    have h₂ := mul_left_cancel₀ hfac h₁
    linarith
  exact_mod_cast h'

#print axioms lowerArcList_card
end OSP.Erdos660

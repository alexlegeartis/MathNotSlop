import Rotation
import Mathlib.Data.Finset.Max

namespace MS
open Set Finset
noncomputable section

def minShift (P : Param) := min 1 P.d
theorem minShift_pos (P : Param) : 0<minShift P := lt_min (by norm_num) P.d_pos
theorem minShift_le_one (P : Param) : minShift P≤1 := min_le_left _ _
theorem minShift_le_d (P : Param) : minShift P≤P.d := min_le_right _ _
theorem minShift_le_a (P : Param) : minShift P≤P.a := (minShift_le_d P).trans (by unfold Param.d; linarith [P.he])

/-- Uniform fixed-distance increase for a possibly discontinuous strict
monotone function on the interior. A finite mesh suffices. -/
theorem mesh_gap (P : Param) :
    ∃ γ : ℝ, 0<γ ∧ ∀ x y, Interior P x → Interior P y →
      minShift P≤y-x → γ≤w P y-w P x := by
  let g := minShift P/4
  have hg : 0<g := by dsimp [g]; linarith [minShift_pos P]
  obtain ⟨N,hN⟩ := exists_nat_gt (P.R/g)
  have hRN : P.R<(N:ℝ)*g := (div_lt_iff₀ hg).mp hN
  have hN0 : 0<N := by
    by_contra hn
    have e : N=0 := by omega
    rw [e,Nat.cast_zero,zero_mul] at hRN
    linarith [P.R_pos]
  let f : ℕ→ℝ := fun j =>
    if 0<(j:ℝ)*g ∧ ((j:ℝ)+1)*g<P.R then
      w P (((j:ℝ)+1)*g)-w P ((j:ℝ)*g) else 1
  have hf : ∀ j, 0<f j := by
    intro j
    unfold f
    split_ifs with h
    · have hlt : (j:ℝ)*g<((j:ℝ)+1)*g := by nlinarith
      exact sub_pos.mpr (strict_increase P ⟨h.1,hlt.trans h.2⟩ ⟨h.1.trans hlt,h.2⟩ hlt)
    · norm_num
  classical
  let S := (range N).image f
  have hS : S.Nonempty := ⟨f 0,mem_image.mpr ⟨0,mem_range.mpr hN0,rfl⟩⟩
  let γ := S.min' hS
  have hγ : 0<γ := by
    obtain ⟨j,hj,hj'⟩ := mem_image.mp (show γ∈S from S.min'_mem hS)
    rw [← hj']; exact hf j
  refine ⟨γ,hγ,?_⟩
  intro x y hx hy hd
  have H : ∃ j : ℕ, x≤(j:ℝ)*g := by
    obtain ⟨j,hj⟩ := exists_nat_gt (x/g)
    exact ⟨j,((div_lt_iff₀ hg).mp hj).le⟩
  let j := Nat.find H
  have hj : x≤(j:ℝ)*g := Nat.find_spec H
  have hj0 : 0<j := by
    by_contra h
    have he : j=0 := by omega
    rw [he,Nat.cast_zero,zero_mul] at hj
    linarith [hx.1]
  have hprev : ¬ x≤((j-1:ℕ):ℝ)*g :=
    Nat.find_min H (by omega)
  have hlt : (j:ℝ)*g<x+g := by
    push_cast [Nat.cast_sub (show 1≤j by omega)] at hprev
    linarith
  have hg' : 4*g=minShift P := by dsimp [g]; ring
  have hj1 : ((j:ℝ)+1)*g<y := by nlinarith
  have hjN : j<N := by
    by_contra hn
    have hc : (N:ℝ)≤j := by exact_mod_cast (le_of_not_gt hn)
    have hm := mul_le_mul_of_nonneg_right hc hg.le
    linarith [hy.2]
  have hjI : 0<(j:ℝ)*g ∧ ((j:ℝ)+1)*g<P.R := ⟨hx.1.trans_le hj,hj1.trans hy.2⟩
  have hmem : f j∈S := mem_image.mpr ⟨j,mem_range.mpr hjN,rfl⟩
  have hmin : γ≤f j := S.min'_le _ hmem
  have hfj : f j = w P (((j:ℝ)+1)*g)-w P ((j:ℝ)*g) := by unfold f; rw [if_pos hjI]
  rw [hfj] at hmin
  have hw1 := (w_profile P).mono hj
  have hw2 := (w_profile P).mono hj1.le
  linarith

theorem uniform_gap (P : Param) :
    ∃ γ : ℝ, 0<γ ∧ ∀ x y, Interior P x → minShift P≤|y-x| →
      γ≤|w P y-w P x| := by
  obtain ⟨c,hc,hcB⟩ := interior_bounds P
  obtain ⟨g,hg,hgB⟩ := mesh_gap P
  refine ⟨min c g,lt_min hc hg,?_⟩
  intro x y hx hd
  by_cases hy0 : y≤0
  · rw [(w_profile P).low y hy0,zero_sub,abs_neg,abs_of_nonneg ((w_profile P).nonneg x)]
    exact (min_le_left _ _).trans (hcB x hx).1
  by_cases hyR : P.R≤y
  · rw [(w_profile P).high y hyR,abs_of_nonneg (sub_nonneg.mpr ((w_profile P).le_one x))]
    have h := (hcB x hx).2
    exact (min_le_left _ _).trans (by linarith)
  have hy : Interior P y := ⟨lt_of_not_ge hy0,lt_of_not_ge hyR⟩
  by_cases hxy : x≤y
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hd
    rw [abs_of_nonneg (sub_nonneg.mpr ((w_profile P).mono hxy))]
    exact (min_le_right _ _).trans (hgB x y hx hy hd)
  · have hyx : y≤x := le_of_lt (lt_of_not_ge hxy)
    rw [abs_of_nonpos (sub_nonpos.mpr hyx)] at hd
    rw [abs_of_nonpos (sub_nonpos.mpr ((w_profile P).mono hyx))]
    have h := hgB y x hy hx (by linarith)
    exact (min_le_right _ _).trans (by linarith)

theorem three_gaps (P : Param) :
    ∃ γ : ℝ, 0<γ ∧ ∀ x, Interior P x →
      γ≤|A (w P) x-w P x| ∧ γ≤|B P (w P) x-w P x| ∧ γ≤|F P (w P) x-w P x| := by
  obtain ⟨γ,hγ,h⟩ := uniform_gap P
  refine ⟨γ,hγ,?_⟩
  intro x hx
  refine ⟨h x (x+1) hx ?_,h x (x-P.d) hx ?_,h x (x-P.a) hx ?_⟩
  · rw [show x+1-x=1 by ring,abs_one]; exact minShift_le_one P
  · rw [show x-P.d-x= -P.d by ring,abs_neg,abs_of_pos P.d_pos]; exact minShift_le_d P
  · rw [show x-P.a-x= -P.a by ring,abs_neg,abs_of_pos P.a_pos]; exact minShift_le_a P

end
end MS

import Stability

namespace OSP.HeilbronnRounding
open scoped BigOperators

def ramp (c x : ℝ) : ℝ := max (x-c) 0
noncomputable def primitive (c x : ℝ) : ℝ := (ramp c x)^2/2
noncomputable def trap (Δ : ℝ) (f : ℝ→ℝ) (x : ℝ) : ℝ := Δ/2*(f x+f (x+Δ))

theorem ramp_local (c x Δ : ℝ) (hΔ : 0≤Δ) :
    trap Δ (ramp c) x-(primitive c (x+Δ)-primitive c x) =
      if x≤c ∧ c<x+Δ then (c-x)*(x+Δ-c)/2 else 0 := by
  unfold trap primitive ramp
  by_cases ha : x≤c
  · rw [max_eq_right (sub_nonpos.mpr ha)]
    by_cases hb : c<x+Δ
    · rw [if_pos ⟨ha,hb⟩,max_eq_left (sub_nonneg.mpr hb.le)]
      ring
    · rw [if_neg (fun h=>hb h.2),max_eq_right (sub_nonpos.mpr (le_of_not_gt hb))]
      ring
  · rw [if_neg (fun h=>ha h.1),max_eq_left (sub_nonneg.mpr (le_of_not_ge ha)),
      max_eq_left (by linarith only [hΔ,le_of_not_ge ha] : 0≤x+Δ-c)]
    ring

theorem ramp_grid_error (c Δ : ℝ) (hΔ : 0<Δ) (n : ℕ) :
    0≤(∑ i∈Finset.range n,trap Δ (ramp c) ((i:ℝ)*Δ))-(primitive c ((n:ℝ)*Δ)-primitive c 0) ∧
    (∑ i∈Finset.range n,trap Δ (ramp c) ((i:ℝ)*Δ))-(primitive c ((n:ℝ)*Δ)-primitive c 0)≤Δ^2/8 := by
  let f : ℕ→ℝ := fun i => trap Δ (ramp c) ((i:ℝ)*Δ) -
    (primitive c (((i+1:ℕ):ℝ)*Δ)-primitive c ((i:ℝ)*Δ))
  have hf (i:ℕ) : f i = if (i:ℝ)*Δ≤c ∧ c<(i:ℝ)*Δ+Δ
        then (c-(i:ℝ)*Δ)*((i:ℝ)*Δ+Δ-c)/2 else 0 := by
    dsimp [f]
    push_cast
    rw [add_mul,one_mul]
    exact ramp_local _ _ _ hΔ.le
  have same : (∑ i∈Finset.range n,f i) =
      (∑ i∈Finset.range n,trap Δ (ramp c) ((i:ℝ)*Δ))-(primitive c ((n:ℝ)*Δ)-primitive c 0) := by
    dsimp [f]
    rw [Finset.sum_sub_distrib]
    have T := Finset.sum_range_sub (fun i : ℕ => primitive c ((i:ℝ)*Δ)) n
    simpa using congrArg (fun w => (∑ i∈Finset.range n,trap Δ (ramp c) ((i:ℝ)*Δ)) - w) T
  rw [← same]
  have hn (i:ℕ) : 0≤f i := by
    rw [hf]; split_ifs with h
    · exact div_nonneg (mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2.le)) (by norm_num)
    · exact le_rfl
  refine ⟨Finset.sum_nonneg (fun i _=>hn i),?_⟩
  by_cases H : ∃ k∈Finset.range n,(k:ℝ)*Δ≤c ∧ c<(k:ℝ)*Δ+Δ
  · obtain ⟨k,hk,hkw⟩ := H
    rw [Finset.sum_eq_single_of_mem k hk]
    · rw [hf,if_pos hkw]
      nlinarith only [sq_nonneg ((c-(k:ℝ)*Δ)-((k:ℝ)*Δ+Δ-c))]
    · intro j _ hj
      rw [hf]
      apply if_neg
      intro hw
      rcases lt_or_gt_of_ne hj with h|h
      · have Hc : (j:ℝ)+1≤(k:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
        have C := mul_le_mul_of_nonneg_right Hc hΔ.le
        linarith only [C,hw.2,hkw.1]
      · have Hc : (k:ℝ)+1≤(j:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
        have C := mul_le_mul_of_nonneg_right Hc hΔ.le
        linarith only [C,hkw.2,hw.1]
  · have Z : ∑ i∈Finset.range n,f i=0 := Finset.sum_eq_zero (fun i hi=>by
      rw [hf,if_neg (fun H' => H ⟨i,hi,H'⟩)])
    rw [Z]
    positivity

theorem trap_eq_sample (f : ℝ→ℝ) (n : ℕ) (Δ : ℝ) (hper : f ((n:ℝ)*Δ)=f 0) :
    (∑ i∈Finset.range n,trap Δ f ((i:ℝ)*Δ)) = Δ * ∑ i∈Finset.range n,f ((i:ℝ)*Δ) := by
  have E (i : ℕ) : f ((i:ℝ)*Δ+Δ)=f (((i+1:ℕ):ℝ)*Δ) := by congr 1; push_cast; ring
  have H := Finset.sum_range_sub (fun i : ℕ => f ((i:ℝ)*Δ)) n
  rw [Finset.sum_sub_distrib] at H
  simp only [Nat.cast_zero,zero_mul,hper,sub_self] at H
  unfold trap
  simp_rw [E,← Finset.mul_sum, Finset.sum_add_distrib]
  linarith only [congrArg (fun x : ℝ=>Δ*x) H]

#print axioms ramp_grid_error
#print axioms trap_eq_sample
end OSP.HeilbronnRounding

import Bellman

namespace MS
open Set
noncomputable section

theorem val_half_lower {A B F : ℝ} (hB : B≤A) (hF : F≤A) (hBn : 0≤B) (hFn : 0≤F) :
    A/2 ≤ val A B F := by
  let q := colP A B F
  have hq := col_mem hB hF
  have hh : 0≤(1-q)*B+q*F :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) hBn) (mul_nonneg hq.1 hFn)
  calc
    A/2 ≤ A/2 + ((1-q)*B+q*F)/2 := by linarith
    _ = mix (1/2) q A B F A := by unfold mix avg; ring
    _ = val A B F := col_value hB hF _

theorem val_half_upper {A B F : ℝ} (hB : B≤A) (hF : F≤A) (hFB : F≤B) (hA : A≤1) :
    val A B F ≤ (1+B)/2 := by
  rw [← row_value hB hF (1/2)]
  have hp := row_mem hB hF
  have h1 : avg (1/2) A B ≤ (1+B)/2 := by unfold avg; linarith
  have h2 : avg (1/2) F A ≤ (1+B)/2 := by unfold avg; linarith
  exact (avg_mono hp.1 hp.2 h1 h2).trans_eq (avg_same _ _)

theorem half_lower (P : Param) {x : ℝ} (hx : 0<x) :
    w P (x+1) ≤ 2*w P x := by
  by_cases hy : P.R≤x
  · rw [(w_profile P).high x hy]
    linarith [(w_profile P).le_one (x+1)]
  have hi : Interior P x := ⟨hx,lt_of_not_ge hy⟩
  have h := val_half_lower (B_le_A (P:=P) (w_profile P).mono x) (F_le_A (P:=P) (w_profile P).mono x)
    ((w_profile P).nonneg _) ((w_profile P).nonneg _)
  rw [← T_inside P (w P) hi,T_fixed] at h
  unfold A at h
  linarith

theorem half_upper (P : Param) {x : ℝ} (hx : x<P.R) :
    1-w P (x-P.d) ≤ 2*(1-w P x) := by
  by_cases hy : x≤0
  · rw [(w_profile P).low x hy]
    linarith [(w_profile P).nonneg (x-P.d)]
  have hi : Interior P x := ⟨lt_of_not_ge hy,hx⟩
  have hFB : F P (w P) x≤B P (w P) x := (w_profile P).mono (by unfold Param.d; linarith [P.he])
  have h := val_half_upper (B_le_A (P:=P) (w_profile P).mono x) (F_le_A (P:=P) (w_profile P).mono x)
    hFB ((w_profile P).le_one _)
  rw [← T_inside P (w P) hi,T_fixed] at h
  unfold B at h
  linarith

theorem iter_lower (P : Param) (N : ℕ) {x : ℝ} (hx : 0<x) :
    w P (x+N) ≤ (2:ℝ)^N * w P x := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ, show x+((N:ℝ)+1)=(x+1)+N by ring,pow_succ]
    calc
      _ ≤ (2:ℝ)^N * w P (x+1) := ih (by linarith)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (half_lower P hx) (by positivity)

theorem iter_upper (P : Param) (N : ℕ) {x : ℝ} (hx : x<P.R) :
    1-w P (x-N*P.d) ≤ (2:ℝ)^N*(1-w P x) := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ,show x-((N:ℝ)+1)*P.d=(x-P.d)-N*P.d by ring,pow_succ]
    calc
      _ ≤ (2:ℝ)^N*(1-w P (x-P.d)) := ih (by linarith [P.d_pos])
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (half_upper P hx) (by positivity)

/-- Uniform positive gap from the two absorption values. -/
theorem interior_bounds (P : Param) :
    ∃ c : ℝ, 0<c ∧ ∀ x, Interior P x → c≤w P x ∧ w P x≤1-c := by
  obtain ⟨N,hN⟩ := exists_nat_gt P.R
  obtain ⟨M,hM⟩ := exists_nat_gt (P.R/P.d)
  let c := min ((2:ℝ)^N)⁻¹ ((2:ℝ)^M)⁻¹
  refine ⟨c,lt_min (by positivity) (by positivity),?_⟩
  intro x hx
  have h1 := iter_lower P N hx.1
  rw [(w_profile P).high _ (by linarith [hx.1])] at h1
  have hL : ((2:ℝ)^N)⁻¹≤w P x := by
    rw [← one_div]
    apply (div_le_iff₀ (show 0<(2:ℝ)^N by positivity)).mpr
    rw [mul_comm]
    exact h1
  have hm : P.R < M*P.d := (div_lt_iff₀ P.d_pos).mp hM
  have h2 := iter_upper P M hx.2
  rw [(w_profile P).low _ (by linarith [hx.2,hm]),sub_zero] at h2
  have hU : ((2:ℝ)^M)⁻¹≤1-w P x := by
    rw [← one_div]
    apply (div_le_iff₀ (show 0<(2:ℝ)^M by positivity)).mpr
    rw [mul_comm]
    exact h2
  exact ⟨(min_le_left _ _).trans hL,by have := (min_le_right ((2:ℝ)^N)⁻¹ ((2:ℝ)^M)⁻¹).trans hU; linarith⟩

theorem w_interior_strict (P : Param) {x : ℝ} (hx : Interior P x) :
    0<w P x ∧ w P x<1 := by
  obtain ⟨c,hc,h⟩ := interior_bounds P
  exact ⟨hc.trans_le (h x hx).1,by linarith [(h x hx).2]⟩

theorem w_between_implies_interior (P : Param) {x : ℝ} (h0 : 0<w P x) (h1 : w P x<1) :
    Interior P x := by
  constructor
  · by_contra hn
    rw [(w_profile P).low x (le_of_not_gt hn)] at h0
    exact (lt_irrefl _) h0
  · by_contra hn
    rw [(w_profile P).high x (le_of_not_gt hn)] at h1
    exact (lt_irrefl _) h1

end
end MS

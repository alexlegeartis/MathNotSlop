import Base
open Set Metric MeasureTheory
open scoped RealInnerProductSpace Pointwise ENNReal symmDiff
namespace Steiner
noncomputable section

lemma finite_gap {d} (K L : Body d) : volume (car K ∆ car L) ≠ ∞ :=
  ne_top_of_le_ne_top (measure_union_lt_top (finite_car K).lt_top (finite_car L).lt_top).ne
    (measure_mono (by intro x hx; rw [Set.symmDiff_def] at hx; aesop))

lemma gap_comm {d} (K L : Body d) : gap K L = gap L K := by simp [gap, symmDiff_comm]

lemma one_sided_gap {d} {K L : Body d} {R s : ℝ} (hR : 1 ≤ R)
    (hK : Good R K) (hL : Good R L) (hs : 0 < s) (hsR : s ≤ 2*R)
    {x : E d} (hx : x ∈ car K) (hxL : s/2 < infDist x (car L)) :
    κ d * (s/(8*R))^d ≤ gap K L := by
  let t := s/(8*R)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := by
    exact (div_le_iff₀ (by linarith : 0 < 8*R)).2 (by linarith)
  let a := (1-t)•x
  have hsub : (fun y : E d => a+t•y) '' car K ⊆ car K ∆ car L := by
    rintro z ⟨y,hy,rfl⟩
    have hzK : a+t•y ∈ car K := K.convex hx hy (by linarith) ht.le (by ring)
    have hzL : a+t•y ∉ car L := by
      intro hz
      have hb : dist x (a+t•y) ≤ s/4 := calc
        dist x (a+t•y) = ‖t•(x-y)‖ := by rw [dist_eq_norm]; congr 1; dsimp [a]; module
        _ = t*‖x-y‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
        _ ≤ t*(‖x‖+‖y‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le
        _ ≤ t*(2*R) := mul_le_mul_of_nonneg_left (by linarith [norm_bound hK hx,norm_bound hK hy]) ht.le
        _ = s/4 := by dsimp [t]; field_simp; ring
      linarith [infDist_le_dist_of_mem (x:=x) hz]
    rw [Set.symmDiff_def]
    exact Or.inl ⟨hzK,hzL⟩
  have h := measureReal_mono hsub (finite_gap K L)
  change vol ((fun y : E d => a+t•y) '' car K) ≤ gap K L at h
  rw [measure_homothety K a ht.le, hK.2.1, mul_comm] at h
  exact h

theorem volume_gap {d} (hd : 0<d) {K L : Body d} {R : ℝ} (hR : 1 ≤ R)
    (hK : Good R K) (hL : Good R L) :
    κ d * (dist K L/(8*R))^d ≤ gap K L := by
  by_cases hs : dist K L = 0
  · have hKL : K=L := dist_eq_zero.mp hs
    subst L
    simp [gap, vol, Nat.ne_of_gt hd]
  · have hp : 0 < dist K L := lt_of_le_of_ne dist_nonneg (Ne.symm hs)
    have hR' := dist_le_two_R hR hK hL
    have h : (∃ x ∈ car K, dist K L/2 < infDist x (car L)) ∨
        (∃ x ∈ car L, dist K L/2 < infDist x (car K)) := by
      by_contra! hh
      have hh' := hausdorffDist_le_of_infDist (s:=car K) (t:=car L)
        (show 0 ≤ dist K L/2 by positivity) hh.1 hh.2
      change dist K L ≤ dist K L/2 at hh'
      linarith
    rcases h with ⟨x,hx,hxL⟩|⟨x,hx,hxK⟩
    · exact one_sided_gap hR hK hL hp hR' hx hxL
    · rw [gap_comm K L]
      exact one_sided_gap hR hL hK hp hR' hx hxK

lemma equal_diff_volume {d} {K L : Body d} (heq : vol (car K) = vol (car L)) :
    vol (car K \ car L) = vol (car L \ car K) := by
  have h1 := measureReal_sdiff_add_inter (μ:=volume) (s:=car K) (t:=car L) (measurable_car L)
    (finite_car K)
  have h2 := measureReal_sdiff_add_inter (μ:=volume) (s:=car L) (t:=car K) (measurable_car K)
    (finite_car L)
  rw [inter_comm (car L)] at h2
  change vol (car K \ car L) + vol (car K ∩ car L) = vol (car K) at h1
  change vol (car L \ car K) + vol (car K ∩ car L) = vol (car L) at h2
  linarith

lemma gap_eq_twice {d} {K L : Body d} (heq : vol (car K) = vol (car L)) :
    gap K L = 2*vol (car K \ car L) := by
  unfold gap vol
  rw [Set.symmDiff_def,measureReal_union (by
    apply Set.disjoint_left.mpr
    intro x h1 h2
    exact h1.2 h2.1)
    ((measurable_car L).diff (measurable_car K))
    (finite_subset (K:=K) sdiff_subset) (finite_subset (K:=L) sdiff_subset)]
  have he := equal_diff_volume heq
  unfold vol at he
  linarith

end
end Steiner

import GWords

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Strauch
noncomputable section

theorem R_cont_pos (g : ℝ→ℝ) (hg : Measurable g) (hi : Integrable g volume)
    (x : ℝ) (hx : 0 < x) : ContinuousAt (R g) x := by
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (K g y) volume :=
    Eventually.of_forall fun y => ((K_meas g hg).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hb : ∀ᶠ y in 𝓝 x, ∀ᵐ t : ℝ ∂volume, ‖K g y t‖ ≤ (1/(x/2))*‖g t‖ := by
    filter_upwards [Ioi_mem_nhds (show x/2<x by linarith)] with y hy
    change x/2 < y at hy
    filter_upwards with t
    by_cases h : 0 < y ∧ y < t
    · have ht : 0 < t := h.1.trans h.2
      rw [K,if_pos h,norm_div,Real.norm_of_nonneg ht.le,one_div,mul_comm]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (hy.le.trans h.2.le)
    · rw [K,if_neg h,norm_zero]; positivity
  have hc : ∀ᵐ t : ℝ ∂volume, ContinuousAt (fun y => K g y t) x := by
    filter_upwards [volume.ae_ne x] with t ht
    rcases lt_or_gt_of_ne ht with h|h
    · have heq : (fun y => K g y t) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds h] with y hy
        change t < y at hy
        simp [K,show ¬y<t by linarith]
      exact continuousAt_const.congr heq.symm
    · have heq : (fun y => K g y t) =ᶠ[𝓝 x] fun _ => g t/t := by
        filter_upwards [Ioo_mem_nhds hx h] with y hy
        simp [K,hy.1,hy.2]
      exact continuousAt_const.congr heq.symm
  exact continuousAt_of_dominated hm hb (hi.norm.const_mul _) hc

theorem H_cont_pos (n : ℕ) (x : ℝ) (hx : 0 < x) : ContinuousAt (H (n+1)) x :=
  continuousAt_const.mul (R_cont_pos _ (diff_meas _ (H_meas n)) (diffH_integrable n) x hx)

theorem diff_H_above (n : ℕ) (t : ℝ) (ht : ((n+1:ℕ):ℝ) < t) : diff (H n) t = 0 := by
  cases n with
  | zero =>
    rw [diff_H0,indicator_of_notMem]
    intro h; norm_num at ht; linarith [h.2]
  | succ n =>
    unfold diff
    rw [H_zero_above n t (by push_cast at ht ⊢; linarith),
      H_zero_above n (t-1) (by push_cast at ht ⊢; linarith),sub_self]

theorem H_between_pos (n : ℕ) (x b : ℝ) (hx : 0 < x) (hb : 0 < b) :
    H (n+1) x = H (n+1) b - (n+1 : ℕ) * ∫ t in b..x, diff (H n) t/t := by
  let c := max (max x b) ((n+1:ℕ):ℝ)+1
  have hxc : x < c := (le_max_left x b).trans (le_max_left _ _)|>.trans_lt (by dsimp [c]; linarith)
  have hbc : b < c := (le_max_right x b).trans (le_max_left _ _)|>.trans_lt (by dsimp [c]; linarith)
  have hc : 0 < c := hx.trans hxc
  have hd : ∀ t > c, diff (H n) t = 0 := by
    intro t ht
    exact diff_H_above n t ((le_max_right (max x b) _).trans_lt (by dsimp [c] at ht; linarith))
  rw [H_succ,H_succ,R_eq_tail _ x c hx hxc hd,R_eq_tail _ b c hb hbc hd,
    ← intervalIntegral.integral_add_adjacent_intervals
      (interval_diff_integrable n b x hb hx) (interval_diff_integrable n x c hx hc)]
  ring

/-- At each positive endpoint the finite word primitives have finite matching
    limits, because the actual recurrence is continuous there. In particular
    this makes the constants of H_n determinable from the rightmost zero. -/
theorem H_primitive_constants (n j : ℕ) :
    ∃ E : Terms, Good (n+1) E ∧
      EqOn (fun x => (H (n+1) (mid j)-H (n+1) x)/((n+1:ℕ):ℝ))
        (evalTerms (mid j) E) (cell j) ∧
      Tendsto (evalTerms (mid j) E) (𝓝[<] ((j:ℝ)+1))
        (𝓝 ((H (n+1) (mid j)-H (n+1) ((j:ℝ)+1))/((n+1:ℕ):ℝ))) ∧
      (0 < j → Tendsto (evalTerms (mid j) E) (𝓝[>] (j:ℝ))
        (𝓝 ((H (n+1) (mid j)-H (n+1) j)/((n+1:ℕ):ℝ)))) := by
  obtain ⟨L,hL,hEL⟩ := H_rep n j
  obtain ⟨M,hM,hEM⟩ := shifted_rep n j (H_rep n)
  let N := L ++ scaled (-1) M
  let E := pref 0 N
  have hN : ∀ c ∈ N, c.2.length ≤ n ∧ ∀ a ∈ c.2, a < n+1 := by
    intro c hc
    rcases List.mem_append.1 hc with h|h
    · exact ⟨(hL c h).1,fun a ha => Nat.lt_succ_of_lt ((hL c h).2 a ha)⟩
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.1 h
      exact hM d hd
  have hE : Good (n+1) E := by
    intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.1 hc
    refine ⟨by simpa using Nat.succ_le_succ (hN d hd).1,?_⟩
    intro a ha
    rcases List.mem_cons.1 ha with h|h
    · simp [h]
    · exact (hN d hd).2 a h
  have heq : EqOn (fun x => (H (n+1) (mid j)-H (n+1) x)/((n+1:ℕ):ℝ))
      (evalTerms (mid j) E) (cell j) := by
    intro x hx
    have hh : (∫ t in mid j..x, diff (H n) t/t) =
       ∫ t in mid j..x, evalTerms (mid j) N t/(t-(↑0:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' := uIcc_sub_cell j (mid_mem j) hx ht
      have h1 := hEL ht'
      have h2 := hEM ht'
      change H n t = evalTerms (mid j) L t at h1
      change H n (t-1) = evalTerms (mid j) M t at h2
      change diff (H n) t/t = evalTerms (mid j) N t/(t-(↑0:ℝ))
      dsimp only [N]
      rw [diff,h1,h2,eval_append,eval_scaled]
      simp only [sub_zero]; ring
    change (H (n+1) (mid j)-H (n+1) x)/((n+1:ℕ):ℝ) = evalTerms (mid j) (pref 0 N) x
    rw [H_between_pos n x (mid j) (cell_pos j hx) (cell_pos j (mid_mem j)),hh,
      eval_pref (mid j) x j 0 (mid_mem j) hx]
    field_simp
    ring
  refine ⟨E,hE,heq,?_,?_⟩
  · have hcont : ContinuousAt (fun x => (H (n+1) (mid j)-H (n+1) x)/((n+1:ℕ):ℝ)) ((j:ℝ)+1) :=
      (continuousAt_const.sub (H_cont_pos n _ (by positivity))).div_const _
    have ht := hcont.tendsto.mono_left (show 𝓝[<] ((j:ℝ)+1) ≤ 𝓝 ((j:ℝ)+1) from nhdsWithin_le_nhds)
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show (j:ℝ)<(j:ℝ)+1 by linarith))] with x hx1 hx0
    exact heq ⟨hx0,hx1⟩
  · intro hj
    have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
    have hcont : ContinuousAt (fun x => (H (n+1) (mid j)-H (n+1) x)/((n+1:ℕ):ℝ)) (j:ℝ) :=
      (continuousAt_const.sub (H_cont_pos n _ hj')).div_const _
    have ht := hcont.tendsto.mono_left (show 𝓝[>] (j:ℝ) ≤ 𝓝 (j:ℝ) from nhdsWithin_le_nhds)
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (j:ℝ)<(j:ℝ)+1 by linarith))] with x hx0 hx1
    exact heq ⟨hx0,hx1⟩

/-- A cumulative polynomial moment has the indicated finite primitive on the
    cell. Both endpoint values are limits of that local primitive, and the
    moment starts at zero, fixing its constants left-to-right. -/
theorem moment_constants (n j k : ℕ) :
    ∃ f : ℝ→ℝ, PolyRep (n+1) j (mid j) f ∧
      EqOn f (fun x => ∫ t in mid j..x, t^k*H (n+1) t) (cell j) ∧
      Tendsto f (𝓝[>] (j:ℝ)) (𝓝 (∫ t in mid j..(j:ℝ), t^k*H (n+1) t)) ∧
      Tendsto f (𝓝[<] ((j:ℝ)+1)) (𝓝 (∫ t in mid j..((j:ℝ)+1), t^k*H (n+1) t)) := by
  obtain ⟨L,hL,hE⟩ := H_rep (n+1) j
  let f := fun x => ∫ t in mid j..x, t^k*evalTerms (mid j) L t
  have hF : PolyRep (n+1) j (mid j) f := terms_moment_rep (n+1) j (mid j) (mid_mem j) L hL k
  have heq : EqOn f (fun x => ∫ t in mid j..x, t^k*H (n+1) t) (cell j) := by
    intro x hx
    apply intervalIntegral.integral_congr
    intro t ht
    exact congrArg (fun a : ℝ => t^k*a) (hE (uIcc_sub_cell j (mid_mem j) hx ht)).symm
  have hc : Continuous (fun x => ∫ t in mid j..x, t^k*H (n+1) t) :=
    intervalIntegral.continuous_primitive (weighted_integrable_H n k) (mid j)
  refine ⟨f,hF,heq,?_,?_⟩
  · have ht := (hc.continuousAt (x:=(j:ℝ))).tendsto.mono_left
        (show 𝓝[>] (j:ℝ) ≤ 𝓝 (j:ℝ) from nhdsWithin_le_nhds)
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (j:ℝ)<(j:ℝ)+1 by linarith))] with x hx0 hx1
    exact (heq ⟨hx0,hx1⟩).symm
  · have ht := (hc.continuousAt (x:=((j:ℝ)+1))).tendsto.mono_left
        (show 𝓝[<] ((j:ℝ)+1) ≤ 𝓝 ((j:ℝ)+1) from nhdsWithin_le_nhds)
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show (j:ℝ)<(j:ℝ)+1 by linarith))] with x hx1 hx0
    exact (heq ⟨hx0,hx1⟩).symm

end
end Strauch

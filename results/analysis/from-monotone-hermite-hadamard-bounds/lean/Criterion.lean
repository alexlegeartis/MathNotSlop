import Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace FromHH
open Set Filter MeasureTheory intervalIntegral

theorem jet_interval_integrable (f : Jet) (hf : Smooth f) (j : ℕ) {u v : ℝ}
    (hu : 0≤u) (huv : u≤v) (hv : v≤1) : IntervalIntegrable (f j) volume u v :=
  ((smooth_cont f hf j).mono (interval_sub hu hv)).intervalIntegrable_of_Icc huv

theorem int_le_const (f : Jet) (hf : Smooth f) (j : ℕ) {u v C : ℝ}
    (hu : 0≤u) (huv : u≤v) (hv : v≤1) (h : ∀ x∈Icc u v, f j x≤C) :
    (∫ t in u..v,f j t)≤(v-u)*C := by
  have H := integral_mono_on huv (jet_interval_integrable f hf j hu huv hv)
    (intervalIntegrable_const (c:=C)) h
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using H

theorem int_ge_const (f : Jet) (hf : Smooth f) (j : ℕ) {u v C : ℝ}
    (hu : 0≤u) (huv : u≤v) (hv : v≤1) (h : ∀ x∈Icc u v, C≤f j x) :
    (v-u)*C≤(∫ t in u..v,f j t) := by
  have H := integral_mono_on huv (intervalIntegrable_const (c:=C))
    (jet_interval_integrable f hf j hu huv hv) h
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using H

theorem tangent (f : Jet) (hf : Smooth f) (j : ℕ) (hm : MonotoneOn (f (j+1)) I)
    {c x : ℝ} (hc : c∈I) (hx : x∈I) :
    f j c+(x-c)*f (j+1) c≤f j x := by
  rcases le_total x c with h|h
  · have H := int_le_const f hf (j+1) hx.1 h hc.2
      (fun z hz ↦ hm (interval_sub hx.1 hc.2 hz) hc hz.2)
    rw [jet_int f hf j hx.1 h hc.2] at H
    linarith
  · have H := int_ge_const f hf (j+1) hc.1 h hx.2
      (fun z hz ↦ hm hc (interval_sub hc.1 hx.2 hz) hz.1)
    rw [jet_int f hf j hc.1 h hx.2] at H
    linarith

theorem affine_integral (u v c A B : ℝ) (huv : u≤v) :
    (∫ t in u..v, A+(t-c)*B)=(v-u)*(A+((v+u)/2-c)*B) := by
  let F : ℝ→ℝ := fun t ↦ A*t+(t-c)^2*(B/2)
  have hd (t : ℝ) : HasDerivAt F (A+(t-c)*B) t := by
    have hlin : HasDerivAt (fun z : ℝ ↦ A*z) A t := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul A
    have hsq := (((hasDerivAt_id t).sub_const c).pow 2).mul_const (B/2)
    have he : (2:ℝ)*(t-c)^(2-1)*1*(B/2)=(t-c)*B := by ring
    have hsq' : HasDerivAt (fun z : ℝ ↦ (z-c)^2*(B/2)) ((t-c)*B) t := by
      change HasDerivAt (fun z : ℝ ↦ (z-c)^2*(B/2)) ((2:ℝ)*(t-c)^(2-1)*1*(B/2)) t at hsq
      rwa [he] at hsq
    exact hlin.add hsq' 
  have hc : ContinuousOn F (Icc u v) := (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
  have hi : IntervalIntegrable (fun t ↦ A+(t-c)*B) volume u v := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [integral_eq_sub_of_hasDerivAt_of_le huv hc (fun t _ ↦ hd t) hi]
  dsimp [F]; ring

theorem tangent_average (f : Jet) (hf : Smooth f) (j k : ℕ)
    (hm : MonotoneOn (f (j+1)) I) :
    f j (b (k+1))+(mid k-b (k+1))*f (j+1) (b (k+1))≤
      (∫ t in b k..1,f j t)/a k := by
  let A := f j (b (k+1)); let B := f (j+1) (b (k+1)); let c := b (k+1)
  have hi : IntervalIntegrable (fun t ↦ A+(t-c)*B) volume (b k) 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have h := integral_mono_on (b_mem k).2 hi
    (jet_interval_integrable f hf j (b_mem k).1 (b_mem k).2 le_rfl)
    (fun x hx ↦ tangent f hf j hm (b_mem (k+1)) (interval_sub (b_mem k).1 le_rfl hx))
  rw [affine_integral _ _ _ _ _ (b_mem k).2] at h
  apply (le_div_iff₀ (a_pos k)).2
  have hlen : 1-b k=a k := by unfold b; ring
  have hmid : (1+b k)/2=mid k := by unfold mid b; ring
  rw [hlen,hmid] at h
  dsimp [A,B,c] at h
  simpa only [mul_comm] using h

theorem upper_from_cap (f : Jet) (hf : Smooth f) (hn : NonnegHigh f)
    {k : ℕ} (hk : 1≤k) (C : ℝ)
    (hc : ∀ x∈Icc (b (k+1)) 1, f (2*(k+1)) x≤C)
    (hgap : r k*C≤(mid k-b (k+1))*f (2*k+1) (b (k+1))) :
    U f (k+1)≤U f k := by
  have hm := jet_mono f hf (2*k+1) (hn _ (by omega))
  have hta := tangent_average f hf (2*k) k hm
  have hi := int_le_const f hf (2*(k+1)) (b_mem (k+1)).1 (b_mem (k+1)).2 le_rfl hc
  have hlen : 1-b (k+1)=a (k+1) := by unfold b; ring
  rw [hlen] at hi
  have H : r k*(∫ t in b (k+1)..1, f (2*(k+1)) t)/a (k+1) ≤ r k*C := by
    apply (div_le_iff₀ (a_pos (k+1))).2
    have hp := mul_le_mul_of_nonneg_left hi (r_pos k).le
    linarith
  have hnon : 0≤((∫ t in b k..1,f (2*k) t)/a k-
    f (2*k) (b (k+1))-r k*(∫ t in b (k+1)..1,f (2*(k+1)) t)/a (k+1)) := by
    linarith
  rw [←sub_nonneg,integral_diff f hf hk]
  exact mul_nonneg (d_pos k).le hnon

theorem direct_test (f : Jet) (hf : Smooth f) (hn : NonnegHigh f)
    (ht : ∀ k≥1, f (2*(k+1)) 1≤(mid k-b (k+1))/r k*f (2*k+1) (b (k+1))) : Nested f := by
  intro k hk
  refine ⟨lower_nested f hf hn hk, upper_from_cap f hf hn hk (f (2*(k+1)) 1) ?_ ?_⟩
  · intro x hx
    exact (jet_mono f hf (2*(k+1)) (hn _ (by omega)))
      (interval_sub (b_mem (k+1)).1 le_rfl hx) (show (1:ℝ)∈I from ⟨by norm_num,le_rfl⟩) hx.2
  · have h := mul_le_mul_of_nonneg_left (ht k hk) (r_pos k).le
    have e : r k*((mid k-b (k+1))/r k*f (2*k+1) (b (k+1))) =
        (mid k-b (k+1))*f (2*k+1) (b (k+1)) := by
      field_simp [ne_of_gt (r_pos k)]
    rwa [e] at h

theorem half_step (f : Jet) (hf : Smooth f) (hn : NonnegHigh f) (hg : Growth f)
    (j : ℕ) (hj : 3≤j) {u v : ℝ} (hu : u∈I) (hv : v∈I) (huv : u≤v)
    (hsmall : v-u≤3/16) : f j v≤(8/5)*f j u := by
  have hm := jet_mono f hf j (hn (j+1) (by omega))
  have H := int_le_const f hf (j+1) hu.1 huv hv.2
    (fun x hx ↦ (hg j hj x (interval_sub hu.1 hv.2 hx)).trans
      (mul_le_mul_of_nonneg_left (hm (interval_sub hu.1 hv.2 hx) hv hx.2) (by norm_num)))
  rw [jet_int f hf j hu.1 huv hv.2] at H
  have H' := mul_le_mul_of_nonneg_right hsmall (mul_nonneg (by norm_num : (0:ℝ)≤2) (hn j hj v hv))
  linarith

theorem derivative_criterion (f : Jet) (hf : Smooth f) (hn : NonnegHigh f) (hg : Growth f) :
    Nested f := by
  intro k hk
  let j := 2*k+1
  let c := b (k+1)
  have hj : 3≤j := by dsimp [j]; omega
  have hc : c∈I := b_mem (k+1)
  have ht (x : ℝ) (hx : x∈Icc c 1) : f (2*(k+1)) x≤6*f j c := by
    have hxI : x∈I := interval_sub hc.1 le_rfl hx
    let m := (x+c)/2
    have hcm : c≤m := by dsimp [m]; linarith [hx.1]
    have hmx : m≤x := by dsimp [m]; linarith [hx.1]
    have hm : m∈I := ⟨hc.1.trans hcm,hmx.trans hxI.2⟩
    have hlen : x-c≤3/8 := by
      have H := a_succ_le_eighth hk
      change x-(1-a (k+1))≤3/8
      linarith [hx.2]
    have h1 := half_step f hf hn hg j hj hc hm hcm (by dsimp [m]; linarith)
    have h2 := half_step f hf hn hg j hj hm hxI hmx (by dsimp [m]; linarith)
    have h3 := hg j hj x hxI
    have e : j+1=2*(k+1) := by dsimp [j]; omega
    rw [e] at h3
    linarith [hn j hj c hc]
  refine ⟨lower_nested f hf hn hk, upper_from_cap f hf hn hk (6*f j c) ht ?_⟩
  have h := mul_le_mul_of_nonneg_right (gap_six hk) (hn j hj c hc)
  dsimp [j,c] at *
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h

end FromHH

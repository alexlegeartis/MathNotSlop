import Transfer
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal Interval

namespace DLS
noncomputable section
set_option maxHeartbeats 1500000

lemma proper_shift {F : ℝ → ℝ} (h : ProperNeg F) (x : ℝ) : ProperNeg (fun t => F (x+t)) := by
  intro c
  obtain ⟨R,hR,ht⟩ := h c
  refine ⟨R+|x|,by positivity,?_⟩
  intro t ht'
  apply ht
  have H := abs_add_le (x+t) (-x)
  rw [show x+t + -x=t by ring,abs_neg] at H
  linarith
lemma proper_combo {F G : ℝ → ℝ} (hf : ProperNeg F) (hg : BddAboveFun G) {a b : ℝ}
    (ha : 0<a) (hb : 0≤b) : ProperNeg (fun t => a*F t+b*G t) := by
  intro c
  obtain ⟨M,hM⟩ := hg
  obtain ⟨R,hR,h⟩ := hf ((c-b*M)/a)
  refine ⟨R,hR,?_⟩
  intro t ht
  have h1 := mul_le_mul_of_nonneg_left (h t ht) ha.le
  have h2 := mul_le_mul_of_nonneg_left (hM t) hb
  have e : a*((c-b*M)/a)=c-b*M := by field_simp [ha.ne']
  linarith
lemma bdd_combo {F G : ℝ → ℝ} (hf : BddAboveFun F) (hg : BddAboveFun G) {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) : BddAboveFun (fun t => a*F t+b*G t) := by
  obtain ⟨M,hM⟩ := hf
  obtain ⟨N,hN⟩ := hg
  exact ⟨a*M+b*N,fun t => add_le_add (mul_le_mul_of_nonneg_left (hM t) ha) (mul_le_mul_of_nonneg_left (hN t) hb)⟩
lemma derivative_both_signs {F : ℝ → ℝ} (hf : Differentiable ℝ F) (hp : ProperNeg F) :
    (∃ x, 0<deriv F x) ∧ (∃ y, deriv F y<0) := by
  obtain ⟨R,hR,h⟩ := hp (F 0-1)
  have hl := h (-R) (by rw [abs_neg,abs_of_pos hR])
  have hr := h R (by rw [abs_of_pos hR])
  constructor
  · obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope F (show -R<0 by linarith) hf.continuous.continuousOn hf.differentiableOn
    refine ⟨x,?_⟩
    rw [he]; exact div_pos (by linarith) (by linarith)
  · obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope F hR hf.continuous.continuousOn hf.differentiableOn
    refine ⟨y,?_⟩
    rw [he]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
def smooth (F : ℝ → ℝ) (h t : ℝ) : ℝ := box (box F 0 h) 0 h t / h^2
lemma C2_zero : C2 (fun _ : ℝ => 0) := by
  refine ⟨differentiable_const _, ?_, ?_⟩ <;> simp [continuous_const]
lemma smooth_C2 {F : ℝ → ℝ} (hc : Continuous F) (h : ℝ) : C2 (smooth F h) := by
  have H := C2_add (box2_C2 hc 0 h 0 h) C2_zero (1/h^2) 1
  have e : smooth F h = fun t => (1/h^2)*box (box F 0 h) 0 h t + 1*(fun _ : ℝ=>0) t := by
    funext t; unfold smooth; ring
  rwa [e]
lemma smooth_proper {F : ℝ → ℝ} (hc : Continuous F) (hp : ProperNeg F) {h : ℝ} (hh : 0<h) :
    ProperNeg (smooth F h) := by
  have H := box_proper (box_cont hc 0 h) (box_proper hc hp hh) hh
  have H' := proper_combo H (show BddAboveFun (fun _ : ℝ => 0) from ⟨0,fun _=>le_rfl⟩)
    (show 0<1/h^2 by positivity) (show (0:ℝ)≤1 by norm_num)
  have e : smooth F h = fun t => (1/h^2)*box (box F 0 h) 0 h t + 1*(fun _ : ℝ=>0) t := by
    funext t; unfold smooth; ring
  rwa [e]
lemma pop_smooth {k : ℕ} {F G : Fin k → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i)) (h : ℝ) (hh : 0<h) (i : Fin k) :
    PopPred F G (smooth (F i) h,smooth (G i) h) := by
  have H := pop_atom F G hF hG i 0
  simp only [zero_add] at H
  have H1 := pop_box hF hG H hh.le
  have H2 := pop_box hF hG H1 hh.le
  have H3 := pop_cone hF hG _ _ _ _ H2 H2 (1/(2*h^2)) (1/(2*h^2)) (by positivity) (by positivity)
  have e (U : ℝ→ℝ) : (fun t => 1/(2*h^2)*box (box U 0 h) 0 h t+1/(2*h^2)*box (box U 0 h) 0 h t)=smooth U h := by
    funext t; unfold smooth; ring
  rwa [e,e] at H3
theorem smooth_family_affine {k : ℕ} (i0 : Fin k) {F G : Fin k → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i)) (hp : ∀ i, ProperNeg (F i))
    (hj : JointMax (PopPred F G)) (h : ℝ) (hh : 0<h) :
    ∃ c : ℝ, ∃ d : Fin k → ℝ, ∀ i x, smooth (G i) h x=d i+c*smooth (F i) h x := by
  let P := PopPred F G
  let U := fun i => smooth (F i) h
  let V := fun i => smooth (G i) h
  have hcU : ∀ i, C2 (U i) := fun i => smooth_C2 (hF i) h
  have hcV : ∀ i, C2 (V i) := fun i => smooth_C2 (hG i) h
  have hpU : ∀ i, ProperNeg (U i) := fun i => smooth_proper (hF i) (hp i) hh
  have hP (i : Fin k) : P (U i,V i) := pop_smooth hF hG h hh i
  have hcone : ConeClosed P := pop_cone hF hG
  obtain ⟨r,hr⟩ := proper_has_max (hcU i0).1.continuous (hpU i0)
  let A0 : ℝ → ℝ := fun t => U i0 (r+t)
  let J0 : ℝ → ℝ := fun t => V i0 (r+t)
  have hA0 : C2 A0 := C2_shift (hcU i0) r
  have hJ0 : C2 J0 := C2_shift (hcV i0) r
  have hpA0 : ProperNeg A0 := proper_shift (hpU i0) r
  have hmax0 : MaxAt A0 0 := by intro t; exact (by simpa [A0] using hr (r+t))
  have hP0 : P (A0,J0) := pop_shift hF hG (hP i0) r
  obtain ⟨L,R,ε,hL,hR,he,hm,hneg⟩ := symmetric_anchor hA0 hpA0 hmax0
  let A : ℝ → ℝ := fun t => A0 t+ε*tri A0 L R t
  let J : ℝ → ℝ := fun t => J0 t+ε*tri J0 L R t
  have hAt : C2 (tri A0 L R) := tri_C2 hA0.1.continuous L R
  have hJt : C2 (tri J0 L R) := tri_C2 hJ0.1.continuous L R
  have hA : C2 A := by simpa [A] using C2_add hA0 hAt 1 ε
  have hJ : C2 J := by simpa [J] using C2_add hJ0 hJt 1 ε
  have hpA : ProperNeg A := by
    simpa [A] using proper_combo hpA0 (tri_bdd hA0.1.continuous (proper_bdd hA0.1.continuous hpA0) hL hR) zero_lt_one he.le
  have hPAt : P (tri A0 L R,tri J0 L R) := pop_tri hF hG hP0 hA0.1.continuous hJ0.1.continuous hL hR
  have hPA : P (A,J) := by simpa [A,J] using hcone A0 J0 _ _ hP0 hPAt 1 ε zero_lt_one he
  let B : (Fin k×ℝ) → ℝ→ℝ := fun i t => U i.1 (i.2+t)
  let K : (Fin k×ℝ) → ℝ→ℝ := fun i t => V i.1 (i.2+t)
  have hB (i : Fin k×ℝ) : C2 (B i) := C2_shift (hcU i.1) i.2
  have hK (i : Fin k×ℝ) : C2 (K i) := C2_shift (hcV i.1) i.2
  have hpB (i : Fin k×ℝ) : ProperNeg (B i) := proper_shift (hpU i.1) i.2
  have hPB (i : Fin k×ℝ) : P (B i,K i) := pop_shift hF hG (hP i.1) i.2
  have hzero (i : Fin k×ℝ) (h : deriv (B i) 0=0) : deriv (K i) 0=0 :=
    balanced_transfer hj hcone hPA (hPB i) hA (hB i) hJ.1 (hK i).1 hpA hm hneg h
      (proper_bdd (hB i).1.continuous (hpB i))
  have hbal (i j : Fin k×ℝ) (a b : ℝ) (ha : 0<a) (hb : 0<b)
      (h : a*deriv (B i) 0+b*deriv (B j) 0=0) :
      a*deriv (K i) 0+b*deriv (K j) 0=0 := by
    let B' : ℝ → ℝ := fun t => a*B i t+b*B j t
    let K' : ℝ → ℝ := fun t => a*K i t+b*K j t
    have H := balanced_transfer hj hcone hPA (hcone _ _ _ _ (hPB i) (hPB j) a b ha hb)
      hA (C2_add (hB i) (hB j) a b) hJ.1 (C2_add (hK i) (hK j) a b).1 hpA hm hneg
      (by rw [deriv_comb (hB i).1 (hB j).1]; exact h)
      (bdd_combo (proper_bdd (hB i).1.continuous (hpB i)) (proper_bdd (hB j).1.continuous (hpB j)) ha.le hb.le)
    rwa [deriv_comb (hK i).1 (hK j).1] at H
  obtain ⟨⟨p,hp⟩,⟨n,hn⟩⟩ := derivative_both_signs (hcU i0).1 (hpU i0)
  have hpos : 0<deriv (B (i0,p)) 0 := by dsimp [B]; rw [deriv_shift (hcU i0).1,add_zero]; exact hp
  have hneg' : deriv (B (i0,n)) 0<0 := by dsimp [B]; rw [deriv_shift (hcU i0).1,add_zero]; exact hn
  obtain ⟨c,hc⟩ := balance_proportional (fun i => deriv (B i) 0) (fun i => deriv (K i) 0)
    (i0,p) (i0,n) hpos hneg' hzero hbal
  have hc' (i : Fin k) (x : ℝ) : deriv (V i) x=c*deriv (U i) x := by
    have H := hc (i,x)
    dsimp [B,K] at H
    rw [deriv_shift (hcV i).1,deriv_shift (hcU i).1,add_zero] at H
    exact H
  refine ⟨c,fun i => V i 0-c*U i 0,?_⟩
  intro i x
  let H : ℝ→ℝ := fun t => V i t-c*U i t
  have hH (t : ℝ) : HasDerivAt H 0 t := by
    have h := ((hcV i).1 t).hasDerivAt.sub (((hcU i).1 t).hasDerivAt.const_mul c)
    exact h.congr_deriv (by rw [hc']; ring)
  have e := is_const_of_deriv_eq_zero (fun t => (hH t).differentiableAt) (fun t => (hH t).deriv) x 0
  dsimp [H] at e
  exact (by change V i x=V i 0-c*U i 0+c*U i x; linarith)

lemma box_lower {F : ℝ → ℝ} (hc : Continuous F) {a b : ℝ} (hab : a≤b) (t M : ℝ)
    (hM : ∀ s∈Icc a b, M≤F (t+s)) : (b-a)*M≤box F a b t := by
  unfold box
  have H := intervalIntegral.integral_mono_on (μ:=volume) hab
    (continuous_const.intervalIntegrable a b) ((hc.comp (continuous_const.add continuous_id)).intervalIntegrable a b) hM
  simpa [intervalIntegral.integral_const,smul_eq_mul] using H
lemma smooth_near {F : ℝ → ℝ} (hc : Continuous F) (x h e : ℝ) (hh : 0<h)
    (H : ∀ t∈Icc x (x+2*h), |F t-F x|≤e) :
    |smooth F h x-F x|≤e := by
  have hb (s : ℝ) (hs : s∈Icc (0:ℝ) h) :
      h*(F x-e) ≤ box F 0 h (x+s) ∧ box F 0 h (x+s) ≤ h*(F x+e) := by
    constructor
    · simpa only [sub_zero] using box_lower hc hh.le (x+s) (F x-e) (fun y hy => by
        have h := abs_le.mp (H (x+s+y) ⟨by linarith [hs.1,hy.1],by linarith [hs.2,hy.2]⟩)
        linarith [h.1])
    · simpa only [sub_zero] using box_mono_bound hc hh.le (x+s) (F x+e) (fun y hy => by
        have h := abs_le.mp (H (x+s+y) ⟨by linarith [hs.1,hy.1],by linarith [hs.2,hy.2]⟩)
        linarith [h.2])
  have h1 := box_lower (box_cont hc 0 h) hh.le x (h*(F x-e)) (fun s hs => (hb s hs).1)
  have h2 := box_mono_bound (box_cont hc 0 h) hh.le x (h*(F x+e)) (fun s hs => (hb s hs).2)
  have hden : 0<h^2 := by positivity
  unfold smooth
  rw [abs_le]
  constructor
  · have H : F x-e ≤ box (box F 0 h) 0 h x/h^2 := (le_div_iff₀ hden).2 (by nlinarith)
    linarith
  · have H : box (box F 0 h) 0 h x/h^2 ≤ F x+e := (div_le_iff₀ hden).2 (by nlinarith)
    linarith
lemma smooth_limit {F : ℝ → ℝ} (hc : Continuous F) (x : ℝ) :
    Tendsto (fun n : ℕ => smooth F (1/(n+1:ℝ)) x) atTop (𝓝 (F x)) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp hc.continuousAt (e/2) (by linarith : 0<e/2)
  have hlim : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hv := Metric.tendsto_nhds.mp hlim (δ/2) (by linarith : 0<δ/2)
  filter_upwards [hv] with n hn
  let h := 1/(n+1:ℝ)
  have hh : 0<h := by dsimp [h]; positivity
  have hsmall : h<δ/2 := by
    change dist h 0 < δ/2 at hn
    rwa [Real.dist_eq,sub_zero,abs_of_pos hh] at hn
  have H (t : ℝ) (ht : t∈Icc x (x+2*h)) : |F t-F x|≤e/2 := by
    have hdist : dist t x<δ := by rw [Real.dist_eq,abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    simpa [Real.dist_eq] using (hδ hdist).le
  have H' := smooth_near hc x h (e/2) hh H
  rw [Real.dist_eq]
  exact H'.trans_lt (by linarith)
theorem continuous_family_affine {k : ℕ} (i0 : Fin k) {F G : Fin k → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i)) (hp : ∀ i, ProperNeg (F i))
    (hE : CompactEmpiricalApprox k) (hcommon : CommonAll F G) :
    ∃ c : ℝ, ∃ d : Fin k → ℝ, ∀ i x, G i x=d i+c*F i x := by
  have hj := empirical_to_population hF hG hp hE hcommon
  obtain ⟨r,hr,hlt⟩ := hp i0 (F i0 0-1)
  have hD : F i0 0-F i0 r ≠ 0 := by
    have h := hlt r (by rw [abs_of_pos hr]); linarith
  let h : ℕ→ℝ := fun n => 1/(n+1:ℝ)
  have hh (n : ℕ) : 0<h n := by dsimp [h]; positivity
  choose c d hcd using fun n => smooth_family_affine i0 hF hG hp hj (h n) (hh n)
  have cross (i : Fin k) (x y : ℝ) :
      (G i x-G i y)*(F i0 0-F i0 r) = (F i x-F i y)*(G i0 0-G i0 r) := by
    have e (n : ℕ) : (smooth (G i) (h n) x-smooth (G i) (h n) y)*
        (smooth (F i0) (h n) 0-smooth (F i0) (h n) r) =
        (smooth (F i) (h n) x-smooth (F i) (h n) y)*
        (smooth (G i0) (h n) 0-smooth (G i0) (h n) r) := by
      rw [hcd n i x,hcd n i y,hcd n i0 0,hcd n i0 r]; ring
    have l := ((smooth_limit (hG i) x).sub (smooth_limit (hG i) y)).mul
      ((smooth_limit (hF i0) 0).sub (smooth_limit (hF i0) r))
    have R := ((smooth_limit (hF i) x).sub (smooth_limit (hF i) y)).mul
      ((smooth_limit (hG i0) 0).sub (smooth_limit (hG i0) r))
    apply tendsto_nhds_unique l
    exact R.congr (fun n => (e n).symm)
  let c0 := (G i0 0-G i0 r)/(F i0 0-F i0 r)
  refine ⟨c0,fun i => G i 0-c0*F i 0,?_⟩
  intro i x
  have e := cross i x 0
  have H : G i x-G i 0=(F i x-F i 0)*c0 := by
    dsimp [c0]
    rw [← mul_div_assoc]
    exact (eq_div_iff hD).mpr e
  linarith

#print axioms continuous_family_affine
end
end DLS

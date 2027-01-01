import Population
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal Interval

namespace DLS
noncomputable section
set_option maxHeartbeats 1500000

def empirical {k n : ℕ} (h : Data k → ℝ) (s : Fin (n+1) → Data k) : ℝ :=
  (∑ i, h (s i))/(n+1 : ℝ)
def empiricalLog {k n : ℕ} (F : Fin k → ℝ → ℝ) (s : Fin (n+1) → Data k) (t : ℝ) : ℝ :=
  empirical (fun p => F p.1 (p.2+t)) s
def CommonAll {k : ℕ} (F G : Fin k → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (s : Fin (n+1) → Data k), ∃ t,
    MaxAt (empiricalLog F s) t ∧ MaxAt (empiricalLog G s) t

/-- A standard compact-space consequence of Varadarajan's empirical-measure theorem
    (Sankhyā 19 (1958), 23--26), explicitly supplied as a typed external premise.
    This is weak approximation of finite measures by equal-weight empirical points
    in the compact support, unrelated to maximum likelihood. Finite measures are
    obtained by normalizing the mass and multiplying back. -/
def CompactEmpiricalApprox (k : ℕ) : Prop :=
  ∀ (μ : Measure (Data k)) (B : ℝ), IsFiniteMeasure μ → μ ≠ 0 → 0≤B →
    (∀ᵐ p ∂μ, |p.2|≤B) →
    ∃ (s : (n : ℕ) → Fin (n+1) → Data k),
      (∀ n i, |(s n i).2|≤B) ∧
      (∀ h : Data k → ℝ, Continuous h →
        Tendsto (fun n => (μ univ).toReal * empirical h (s n)) atTop (𝓝 (∫ p, h p ∂μ)))

lemma empirical_bound {k n : ℕ} (h : Data k → ℝ) (s : Fin (n+1) → Data k) (C : ℝ)
    (hh : ∀ i, h (s i) ≤ C) : empirical h s ≤ C := by
  unfold empirical
  rw [div_le_iff₀ (by positivity)]
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)
  simpa [mul_comm] using H
lemma empirical_lower {k n : ℕ} (h : Data k → ℝ) (s : Fin (n+1) → Data k) (C : ℝ)
    (hh : ∀ i, C ≤ h (s i)) : C ≤ empirical h s := by
  unfold empirical
  rw [le_div_iff₀ (by positivity)]
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)
  simpa [mul_comm] using H
lemma empirical_diff_bound {k n : ℕ} (s : Fin (n+1) → Data k) (h g : Data k → ℝ)
    (ε : ℝ) (he : 0≤ε) (hh : ∀ i, |h (s i)-g (s i)|≤ε) :
    |empirical h s-empirical g s|≤ε := by
  have H : empirical h s-empirical g s=empirical (fun p => h p-g p) s := by
    unfold empirical; rw [Finset.sum_sub_distrib]; ring
  rw [H,abs_le]
  exact ⟨empirical_lower _ _ _ (fun i => (abs_le.mp (hh i)).1),
         empirical_bound _ _ _ (fun i => (abs_le.mp (hh i)).2)⟩
lemma proper_uniform {k : ℕ} {F : Fin k → ℝ → ℝ} (hp : ∀ i, ProperNeg (F i)) (c : ℝ) :
    ∃ R : ℝ, 0<R ∧ ∀ i x, R≤|x| → F i x≤c := by
  choose R hR h using fun i => hp i c
  let T := 1+∑ i, R i
  have hT : 0<T := by dsimp [T]; have H : 0≤∑ i, R i := Finset.sum_nonneg (fun i _ => (hR i).le); linarith
  refine ⟨T,hT,?_⟩
  intro i x hx
  have H : R i ≤ ∑ j, R j := Finset.single_le_sum (fun j _=> (hR j).le) (Finset.mem_univ i)
  exact h i x (by dsimp [T] at hx; linarith)
lemma empirical_max_bounded {k : ℕ} {F : Fin k → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hp : ∀ i, ProperNeg (F i)) (B : ℝ) :
    ∃ R : ℝ, 0<R ∧ ∀ (n : ℕ) (s : Fin (n+1) → Data k), (∀ i, |(s i).2|≤B) →
      ∀ t, MaxAt (empiricalLog F s) t → |t|≤R := by
  let T : Set (Data k) := univ ×ˢ Icc (-B) B
  have hc : IsCompact T := isCompact_univ.prod isCompact_Icc
  obtain ⟨c,hc'⟩ := hc.bddBelow_image (cont_data hF 0).continuousOn
  obtain ⟨R,hR,ht⟩ := proper_uniform hp (c-1)
  let Z := R+|B|+1
  refine ⟨Z,by dsimp [Z]; positivity,?_⟩
  intro n s hs t hmax
  by_contra! hbad
  have h1 : c ≤ empiricalLog F s 0 := by
    exact empirical_lower _ _ _ (fun i => hc' (mem_image_of_mem _ (show s i∈T from ⟨mem_univ _,abs_le.mp (hs i)⟩)))
  have h2 : empiricalLog F s t ≤ c-1 := by
    apply empirical_bound
    intro i
    apply ht
    have H := abs_add_le ((s i).2+t) (-(s i).2)
    rw [show (s i).2+t+ -(s i).2=t by ring,abs_neg] at H
    dsimp [Z] at hbad
    linarith [hs i,le_abs_self B]
  linarith [hmax 0]
lemma moving_uniform {k : ℕ} {F : Fin k → ℝ → ℝ} (hF : ∀ i, Continuous (F i))
    {B R : ℝ} {a : ℝ} {r : ℕ → ℝ} (ha : |a|≤R) (hr : ∀ n, |r n|≤R)
    (hlim : Tendsto r atTop (𝓝 a)) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop, ∀ i : Fin k, ∀ x : ℝ, |x|≤B →
      |F i (x+r n)-F i (x+a)|≤ε := by
  rw [eventually_all]
  intro i
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (s:=Icc (-(B+R)) (B+R)) (hF i).continuousOn
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  have ev := Metric.tendsto_nhds.mp hlim δ hd
  filter_upwards [ev] with n hn
  intro x hx
  have h1 : x+r n∈Icc (-(B+R)) (B+R) := abs_le.mp ((abs_add_le _ _).trans (add_le_add hx (hr n)))
  have h2 : x+a∈Icc (-(B+R)) (B+R) := abs_le.mp ((abs_add_le _ _).trans (add_le_add hx ha))
  have heq : dist (x+r n) (x+a) = dist (r n) a := by rw [Real.dist_eq,Real.dist_eq]; congr 1; ring
  exact (by have H := hδ _ h1 _ h2 (by rwa [heq]); simpa [Real.dist_eq] using H.le)
lemma moving_empirical {k : ℕ} {F : Fin k → ℝ → ℝ} (hF : ∀ i, Continuous (F i))
    {B R : ℝ} {a : ℝ} {r : ℕ → ℝ} (ha : |a|≤R) (hr : ∀ n, |r n|≤R)
    (hlim : Tendsto r atTop (𝓝 a))
    (φ : ℕ→ℕ) (s : (n : ℕ) → Fin (n+1) → Data k) (hs : ∀ n i, |(s n i).2|≤B) :
    Tendsto (fun n => empiricalLog F (s (φ n)) (r n) - empiricalLog F (s (φ n)) a) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [moving_uniform hF ha hr hlim (show 0<ε/2 by linarith)] with n hn
  have H := empirical_diff_bound (s (φ n)) (fun p => F p.1 (p.2+r n)) (fun p => F p.1 (p.2+a))
    (ε/2) (by linarith) (fun i => hn _ _ (hs _ _))
  simp only [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt H (by linarith)
theorem empirical_to_population {k : ℕ} {F G : Fin k → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i)) (hp : ∀ i, ProperNeg (F i))
    (hE : CompactEmpiricalApprox k) (hcommon : CommonAll F G) :
    JointMax (PopPred F G) := by
  intro U V hP
  obtain ⟨μ,hμ,hB,rfl,rfl⟩ := hP
  letI : IsFiniteMeasure μ := hμ
  by_cases hm : μ=0
  · subst μ
    exact ⟨0,fun _=>by simp [PopEval],fun _=>by simp [PopEval]⟩
  obtain ⟨B,hB,hBs⟩ := hB
  obtain ⟨s,hs,hconv⟩ := hE μ B hμ hm hB hBs
  choose t htF htG using fun n => hcommon n (s n)
  obtain ⟨R,hR,hRbound⟩ := empirical_max_bounded hF hp B
  have htb (n : ℕ) : |t n|≤R := hRbound n (s n) (hs n) (t n) (htF n)
  obtain ⟨a,ha,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq (fun n => abs_le.mp (htb n))
  have ha' : |a|≤R := abs_le.mpr ha
  have hr' (n : ℕ) : |t (φ n)|≤R := htb _
  let M := (μ univ).toReal
  have hM : 0<M := ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hm) (measure_ne_top μ _)
  have hcF (v : ℝ) : Tendsto (fun n => M*empiricalLog F (s (φ n)) v) atTop (𝓝 (PopEval F μ v)) :=
    (hconv _ (cont_data hF v)).comp hφ.tendsto_atTop
  have hcG (v : ℝ) : Tendsto (fun n => M*empiricalLog G (s (φ n)) v) atTop (𝓝 (PopEval G μ v)) :=
    (hconv _ (cont_data hG v)).comp hφ.tendsto_atTop
  have hmoving (K : Fin k → ℝ → ℝ) (hK : ∀ i, Continuous (K i)) :
      Tendsto (fun n => M*empiricalLog K (s (φ n)) (t (φ n))) atTop (𝓝 (PopEval K μ a)) := by
    have hdiff := (moving_empirical hK ha' hr' hlim φ s hs).const_mul M
    have hfix := (hconv _ (cont_data hK a)).comp hφ.tendsto_atTop
    have H := hdiff.add hfix
    convert H using 1
    · funext n
      simp only [Function.comp_apply,empiricalLog]
      ring
    · simp [PopEval]
  refine ⟨a,?_ ,?_⟩
  · intro v
    exact le_of_tendsto_of_tendsto' (hcF v) (hmoving F hF) fun n => mul_le_mul_of_nonneg_left (htF (φ n) v) hM.le
  · intro v
    exact le_of_tendsto_of_tendsto' (hcG v) (hmoving G hG) fun n => mul_le_mul_of_nonneg_left (htG (φ n) v) hM.le

#print axioms empirical_to_population
end
end DLS

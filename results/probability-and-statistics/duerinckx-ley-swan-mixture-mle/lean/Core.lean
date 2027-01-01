import Student
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal Interval

namespace DLS
noncomputable section
set_option maxHeartbeats 1500000

def ProperNeg (F : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ |x| → F x ≤ c
def BddAboveFun (F : ℝ → ℝ) : Prop := ∃ c : ℝ, ∀ x, F x ≤ c
def MaxAt (F : ℝ → ℝ) (r : ℝ) : Prop := ∀ t, F t ≤ F r
def StrictMaxAt (F : ℝ → ℝ) (r : ℝ) : Prop := ∀ t, t ≠ r → F t < F r
def C2 (F : ℝ → ℝ) : Prop :=
  Differentiable ℝ F ∧ Differentiable ℝ (deriv F) ∧ Continuous (deriv (deriv F))
lemma strictMax_max {F : ℝ → ℝ} {r : ℝ} (h : StrictMaxAt F r) : MaxAt F r := by
  intro t; by_cases e : t=r
  · rw [e]
  · exact (h t e).le
lemma max_deriv_zero {F : ℝ → ℝ} {r : ℝ} (h : MaxAt F r) : deriv F r = 0 :=
  (show IsLocalMax F r from Filter.Eventually.of_forall h).deriv_eq_zero
lemma proper_bdd {F : ℝ → ℝ} (hc : Continuous F) (hp : ProperNeg F) : BddAboveFun F := by
  obtain ⟨R,hR,ht⟩ := hp 0
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn (show (Icc (-R) R).Nonempty from ⟨0, by constructor <;> linarith⟩)
    hc.continuousOn
  refine ⟨max 0 (F r), ?_⟩
  intro x
  by_cases hx : |x| ≤ R
  · exact (hmax (abs_le.mp hx)).trans (le_max_right _ _)
  · exact (ht x (le_of_not_ge hx)).trans (le_max_left _ _)
lemma proper_has_max {F : ℝ → ℝ} (hc : Continuous F) (hp : ProperNeg F) : ∃ r, MaxAt F r := by
  obtain ⟨R,hR,ht⟩ := hp (F 0-1)
  have hz : (0:ℝ) ∈ Icc (-R) R := by constructor <;> linarith
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hz⟩ hc.continuousOn
  refine ⟨r, ?_⟩
  intro x
  by_cases hx : |x| ≤ R
  · exact hmax (abs_le.mp hx)
  · have hh : F 0 ≤ F r := hmax hz
    linarith [ht x (le_of_not_ge hx)]
lemma proper_gap {F : ℝ → ℝ} (hc : Continuous F) (hp : ProperNeg F)
    (hm : StrictMaxAt F 0) {δ : ℝ} (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t, δ ≤ |t| → F t ≤ F 0 - η := by
  obtain ⟨R,hR,hT⟩ := hp (F 0-1)
  let T := Icc (-max R δ) (max R δ) ∩ {t : ℝ | δ ≤ |t|}
  have hTc : IsCompact T := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hTn : T.Nonempty := ⟨δ, ⟨⟨by linarith [le_max_right R δ], le_max_right _ _⟩, by simpa [abs_of_pos hd]⟩⟩
  obtain ⟨r,hr,hmax⟩ := hTc.exists_isMaxOn hTn hc.continuousOn
  have hr0 : r ≠ 0 := by intro e; have hh := hr.2; simp [e] at hh; linarith
  have hgap := hm r hr0
  let η := min 1 (F 0-F r)
  have he : 0 < η := lt_min (by norm_num) (by linarith)
  refine ⟨η,he,?_⟩
  intro t ht
  by_cases htr : |t| ≤ max R δ
  · have hh : F t ≤ F r := hmax ⟨abs_le.mp htr, ht⟩
    dsimp [η]
    linarith [min_le_right 1 (F 0-F r)]
  · have hh := hT t (le_trans (le_max_left _ _) (le_of_not_ge htr))
    dsimp [η]
    linarith [min_le_left 1 (F 0-F r)]

lemma C2_add {F G : ℝ → ℝ} (hf : C2 F) (hg : C2 G) (a b : ℝ) :
    C2 (fun t => a*F t+b*G t) := by
  have d1 (t : ℝ) : HasDerivAt (fun t => a*F t+b*G t) (a*deriv F t+b*deriv G t) t :=
    (((hf.1 t).hasDerivAt).const_mul a).add (((hg.1 t).hasDerivAt).const_mul b)
  have e1 : deriv (fun t => a*F t+b*G t) = fun t => a*deriv F t+b*deriv G t :=
    funext fun t => (d1 t).deriv
  have d2 (t : ℝ) : HasDerivAt (fun t => a*deriv F t+b*deriv G t)
      (a*deriv (deriv F) t+b*deriv (deriv G) t) t :=
    (((hf.2.1 t).hasDerivAt).const_mul a).add (((hg.2.1 t).hasDerivAt).const_mul b)
  have e2 : deriv (fun t => a*deriv F t+b*deriv G t) =
      fun t => a*deriv (deriv F) t+b*deriv (deriv G) t := funext fun t => (d2 t).deriv
  refine ⟨fun t => (d1 t).differentiableAt, ?_, ?_⟩
  · rw [e1]; exact fun t => (d2 t).differentiableAt
  · rw [e1,e2]; exact (continuous_const.mul hf.2.2).add (continuous_const.mul hg.2.2)
lemma C2_shift {F : ℝ → ℝ} (h : C2 F) (x : ℝ) : C2 (fun t => F (x+t)) := by
  have d1 (t : ℝ) : HasDerivAt (fun t => F (x+t)) (deriv F (x+t)) t := by
    exact ((h.1 (x+t)).hasDerivAt.comp t ((hasDerivAt_const t x).add (hasDerivAt_id t))).congr_deriv (by ring)
  have e1 : deriv (fun t => F (x+t)) = fun t => deriv F (x+t) :=
    funext fun t => (d1 t).deriv
  have d2 (t : ℝ) : HasDerivAt (fun t => deriv F (x+t)) (deriv (deriv F) (x+t)) t := by
    exact ((h.2.1 (x+t)).hasDerivAt.comp t ((hasDerivAt_const t x).add (hasDerivAt_id t))).congr_deriv (by ring)
  have e2 : deriv (fun t => deriv F (x+t)) = fun t => deriv (deriv F) (x+t) :=
    funext fun t => (d2 t).deriv
  refine ⟨fun t => (d1 t).differentiableAt, ?_, ?_⟩
  · rw [e1]; exact fun t => (d2 t).differentiableAt
  · rw [e1,e2]; exact h.2.2.comp (continuous_const.add continuous_id)
lemma deriv_shift {F : ℝ → ℝ} (h : Differentiable ℝ F) (x t : ℝ) :
    deriv (fun s => F (x+s)) t = deriv F (x+t) := by
  exact (((h (x+t)).hasDerivAt.comp t ((hasDerivAt_const t x).add (hasDerivAt_id t))).congr_deriv (by ring)).deriv
lemma deriv_comb {F G : ℝ → ℝ} (hf : Differentiable ℝ F) (hg : Differentiable ℝ G) (a b t : ℝ) :
    deriv (fun s => a*F s+b*G s) t = a*deriv F t+b*deriv G t :=
  ((((hf t).hasDerivAt).const_mul a).add (((hg t).hasDerivAt).const_mul b)).deriv
lemma deriv2_comb {F G : ℝ → ℝ} (hf : C2 F) (hg : C2 G) (a b t : ℝ) :
    deriv (deriv (fun s => a*F s+b*G s)) t =
    a*deriv (deriv F) t+b*deriv (deriv G) t := by
  have e : deriv (fun s => a*F s+b*G s) = fun s => a*deriv F s+b*deriv G s :=
    funext fun s => deriv_comb hf.1 hg.1 a b s
  rw [e,deriv_comb hf.2.1 hg.2.1]
lemma negative_second_strict {F : ℝ → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hf : C2 F) (h0 : deriv F 0=0)
    (h2 : ∀ t ∈ Ioo (-δ) δ, deriv (deriv F) t < 0) :
    ∀ t ∈ Ioo (-δ) δ, t ≠ 0 → F t < F 0 := by
  have hmono : StrictAntiOn (deriv F) (Ioo (-δ) δ) :=
    strictAntiOn_of_deriv_neg (convex_Ioo _ _) hf.2.1.continuous.continuousOn
      (by simpa [isOpen_Ioo.interior_eq] using h2)
  have hzero : (0:ℝ) ∈ Ioo (-δ) δ := ⟨by linarith,hd⟩
  intro t ht htn
  rcases lt_or_gt_of_ne htn with h|h
  · obtain ⟨r,hr,hEq⟩ := exists_deriv_eq_slope F h hf.1.continuous.continuousOn hf.1.differentiableOn
    have hrI : r ∈ Ioo (-δ) δ := ⟨lt_trans ht.1 hr.1, lt_trans hr.2 hd⟩
    have hp := hmono hrI hzero hr.2
    rw [h0,hEq] at hp
    have hpos : 0 < 0-t := by linarith
    exact sub_pos.mp ((div_pos_iff.mp hp).resolve_right (fun k => by linarith [k.2])).1
  · obtain ⟨r,hr,hEq⟩ := exists_deriv_eq_slope F h hf.1.continuous.continuousOn hf.1.differentiableOn
    have hrI : r ∈ Ioo (-δ) δ := ⟨by linarith [hr.1], lt_trans hr.2 ht.2⟩
    have hn := hmono hzero hrI hr.1
    rw [h0,hEq] at hn
    rcases div_neg_iff.mp hn with H|H <;> linarith [H.1,H.2]
lemma stable_anchor {A B : ℝ → ℝ} (ha : C2 A) (hb : C2 B)
    (hp : ProperNeg A) (hm : StrictMaxAt A 0)
    (hn : deriv (deriv A) 0 < 0) (hB0 : deriv B 0 = 0) (hbb : BddAboveFun B) :
    ∃ ε : ℝ, 0 < ε ∧ StrictMaxAt (fun t => A t+ε*B t) 0 := by
  let k := -(deriv (deriv A) 0)/2
  have hk : 0 < k := by dsimp [k]; linarith
  have hAev : ∀ᶠ t : ℝ in 𝓝 0, deriv (deriv A) t < -k :=
    ha.2.2.continuousAt.eventually_lt continuousAt_const (by dsimp [k]; linarith)
  let C := |deriv (deriv B) 0|+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hBev : ∀ᶠ t : ℝ in 𝓝 0, deriv (deriv B) t < C :=
    hb.2.2.continuousAt.eventually_lt continuousAt_const (by dsimp [C]; linarith [le_abs_self (deriv (deriv B) 0)])
  rcases Metric.eventually_nhds_iff.mp (hAev.and hBev) with ⟨δ,hd,hδ⟩
  obtain ⟨η,hη,hgap⟩ := proper_gap ha.1.continuous hp hm hd
  obtain ⟨M,hM⟩ := hbb
  let D := max 1 (M-B 0)
  have hD : 0 < D := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let ε := min (k/(2*C)) (η/(2*D))
  have he : 0 < ε := lt_min (by positivity) (by positivity)
  have heC : ε*C ≤ k/2 := by
    have h := min_le_left (k/(2*C)) (η/(2*D))
    have hh := (le_div_iff₀ (by positivity : 0<2*C)).mp h
    linarith
  have heD : ε*D ≤ η/2 := by
    have h := min_le_right (k/(2*C)) (η/(2*D))
    have hh := (le_div_iff₀ (by positivity : 0<2*D)).mp h
    linarith
  refine ⟨ε,he,?_⟩
  intro t ht
  by_cases hclose : |t| < δ
  · let U : ℝ → ℝ := fun s => 1*A s+ε*B s
    have hU : C2 U := C2_add ha hb 1 ε
    have hU0 : deriv U 0=0 := by
      exact (by rw [show deriv U 0 = 1*deriv A 0+ε*deriv B 0 from deriv_comb ha.1 hb.1 1 ε 0, max_deriv_zero (strictMax_max hm),hB0]; ring)
    have hU2 (s : ℝ) (hs : s ∈ Ioo (-δ) δ) : deriv (deriv U) s < 0 := by
      have hh : dist s 0 < δ := by rw [Real.dist_eq,sub_zero,abs_lt]; exact hs
      obtain ⟨h1,h2⟩ := hδ hh
      rw [show deriv (deriv U) s=1*deriv (deriv A) s+ε*deriv (deriv B) s from deriv2_comb ha hb 1 ε s]
      nlinarith [mul_lt_mul_of_pos_left h2 he]
    have h := negative_second_strict hd hU hU0 hU2 t (abs_lt.mp hclose) ht
    simpa [U] using h
  · have H := hgap t (le_of_not_gt hclose)
    have HB : B t-B 0 ≤ D := by linarith [hM t,le_max_right 1 (M-B 0)]
    nlinarith [mul_le_mul_of_nonneg_left HB he.le]

/-- Joint optimum relation for a class of paired population objectives. -/
def JointMax (P : (ℝ → ℝ) × (ℝ → ℝ) → Prop) : Prop :=
  ∀ F G, P (F,G) → ∃ t, MaxAt F t ∧ MaxAt G t
def ConeClosed (P : (ℝ → ℝ) × (ℝ → ℝ) → Prop) : Prop :=
  ∀ F G U V, P (F,G) → P (U,V) → ∀ a b : ℝ, 0 < a → 0 < b →
    P (fun t => a*F t+b*U t, fun t => a*G t+b*V t)
lemma balanced_transfer {P : (ℝ → ℝ) × (ℝ → ℝ) → Prop}
    (hj : JointMax P) (hcone : ConeClosed P)
    {A J B K : ℝ → ℝ} (hA : P (A,J)) (hB : P (B,K))
    (ha : C2 A) (hb : C2 B) (hJ : Differentiable ℝ J) (hK : Differentiable ℝ K)
    (hp : ProperNeg A) (hm : StrictMaxAt A 0) (hn : deriv (deriv A) 0<0)
    (hB0 : deriv B 0=0) (hbb : BddAboveFun B) :
    deriv K 0=0 := by
  obtain ⟨t,ht,htJ⟩ := hj A J hA
  have ht0 : t=0 := by by_contra h; linarith [hm t h, ht 0]
  have hJ0 : deriv J 0=0 := ht0 ▸ max_deriv_zero htJ
  obtain ⟨ε,he,hmax⟩ := stable_anchor ha hb hp hm hn hB0 hbb
  obtain ⟨s,hs,hsK⟩ := hj _ _ (hcone A J B K hA hB 1 ε zero_lt_one he)
  have hs0 : s=0 := by
    by_contra h
    have hh := hmax s h
    have hh2 := hs 0
    simp only [one_mul] at hh2
    linarith
  subst s
  have hh := max_deriv_zero hsK
  rw [deriv_comb hJ hK, hJ0, mul_zero, zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left he.ne'

/-- Proportional derivatives from the balanced nullspace condition and both signs. -/
lemma balance_proportional {ι : Type*} (F G : ι → ℝ)
    (p n : ι) (hp : 0 < F p) (hn : F n < 0)
    (hzero : ∀ i, F i=0 → G i=0)
    (hbal : ∀ i j a b, 0<a → 0<b → a*F i+b*F j=0 → a*G i+b*G j=0) :
    ∃ c : ℝ, ∀ i, G i=c*F i := by
  let c := G p / F p
  have hcp : G p=c*F p := by dsimp [c]; field_simp [hp.ne']
  have hcn : G n=c*F n := by
    have h := hbal p n (-F n) (F p) (by linarith) hp (by ring)
    rw [hcp] at h
    have hh : F p * (G n-c*F n)=0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hp.ne')
  refine ⟨c,?_⟩
  intro i
  rcases lt_trichotomy (F i) 0 with hi|hi|hi
  · have h := hbal p i (-F i) (F p) (by linarith) hp (by ring)
    rw [hcp] at h
    have hh : F p * (G i-c*F i)=0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hp.ne')
  · rw [hi, mul_zero]; exact hzero i hi
  · have h := hbal n i (F i) (-F n) hi (by linarith) (by ring)
    rw [hcn] at h
    have hh : (-F n) * (G i-c*F i)=0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by linarith))

#print axioms stable_anchor
#print axioms balanced_transfer
#print axioms balance_proportional
end
end DLS

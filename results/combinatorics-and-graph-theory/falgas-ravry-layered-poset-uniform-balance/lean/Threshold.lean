import OptProjection
import SplitCalc

open Finset BigOperators
namespace Layered

variable {s : ℕ} (n : Fin s → ℕ)

/- FRMTZ Theorem 6.4 and (7.1): for the actual ordinal-sum poset,
the existence threshold c_* is the supremum of the achievable entropy
per selected coordinate.  We prove the exact supremum in this finite
model.  The random-poset probability theorem is imported as the cited
mathematical identification, not re-proved in Lean. -/
def feasible (k : ℝ) : Prop :=
  ∃ p : Law (Code n), ∀ Q : Finset (Coord n), k*Q.card ≤ entropy n p Q

noncomputable def variationalThreshold : ℝ := sSup {k | feasible n k}

/- Classical maximum entropy for a finite distribution: Cover--Thomas,
Elements of Information Theory, 2nd ed., Theorem 2.6.4. -/
def ShannonMaxBound : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (p : Law Ω), shannon p ≤ Real.log (Fintype.card Ω)

theorem threshold_of_balanced (hn : ∀ j, 0<n j) (hs : 0<s)
    (hMax : ShannonMaxBound) (h : UniformBalanced n) :
    variationalThreshold n = kappa n := by
  classical
  have ht := total_pos n hn hs
  have hg : IsGreatest {k | feasible n k} (kappa n) := by
    constructor
    · refine ⟨uniform (Code n),fun Q => ?_⟩
      unfold kappa
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ ht).mpr (by simpa only [mul_comm] using h Q)
    · intro k hk
      obtain ⟨p,hp⟩ := hk
      have hh := hp (univ : Finset (Coord n))
      rw [card_univ,card_coord,entropy_full,← shannon] at hh
      have hm := hMax (Code n) p
      rw [card_code] at hm
      exact (le_div_iff₀ ht).mpr (hh.trans hm)
  exact hg.csSup_eq

theorem equal_layer_threshold (s t : ℕ) (hs : 0<s) (ht : 0<t)
    (submod : ShannonSubmodular (fun _ : Fin s => t))
    (hMax : ShannonMaxBound) :
    variationalThreshold (fun _ : Fin s => t) =
      Real.log (1+s*(2^t-1):ℕ)/(s*t:ℕ) := by
  rw [threshold_of_balanced _ (fun _ => ht) hs hMax (equal_layer_balanced s t hs ht submod)]
  simp [kappa,count,total]

noncomputable def x0 (a b : ℕ) : ℝ := ((2:ℝ)^b-2)/(2*2^a+(2^b-2))
noncomputable def xm (b : ℕ) : ℝ := ((2:ℝ)^b-2)/(2+(2^b-2))

theorem dm_pos (b : ℕ) (hb : 2≤b) : (0:ℝ)<2^b-2 := by
  have hh : (4:ℝ) ≤ (2:ℝ)^b := by
    exact_mod_cast (show 4 ≤ (2:ℕ)^b from calc
      4 = 2^2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hb)
  linarith

theorem x0_xm (a b : ℕ) (ha : 0<a) (hb : 2≤b) :
    0 < x0 a b ∧ x0 a b < xm b ∧ xm b < 1 := by
  have hu := dm_pos b hb
  have hC : (2:ℝ) ≤ 2^a := by exact_mod_cast pow2_ge_two ha
  have hden : 0 < (2:ℝ)*2^a+(2^b-2) := by positivity
  have hden' : 0 < (2:ℝ)+(2^b-2) := by linarith
  unfold x0 xm
  refine ⟨by positivity,?_,(div_lt_one hden').mpr (by linarith)⟩
  apply (div_lt_div_iff₀ hden hden').mpr
  nlinarith [mul_pos hu (show (0:ℝ)<2*2^a-2 by linarith)]

theorem x0_peak (a b : ℕ) (hb : 2≤b) :
    G3 a b (x0 a b) = Real.log (M3 a b) := by
  have hu := dm_pos b hb
  have hv : (0:ℝ)<2*2^a := by positivity
  unfold G3 x0
  rw [add_comm (2*2^a:ℝ)]
  rw [splitH_peak hu hv,cast_M3]
  congr 1
  ring

theorem xm_peak (b : ℕ) (hb : 2≤b) :
    F3 b (xm b) = b*Real.log 2 := by
  have hu := dm_pos b hb
  unfold F3 xm
  rw [add_comm (2:ℝ),splitH_peak hu (by norm_num)]
  rw [show (2:ℝ)^b-2+2=2^b by ring,Real.log_pow]

theorem F3_increases (b : ℕ) (hb : 2≤b) :
    StrictMonoOn (F3 b) (Set.Icc 0 (xm b)) := by
  unfold F3 xm
  rw [add_comm (2:ℝ)]
  exact splitH_increases (dm_pos b hb) (by norm_num)

theorem G3_decreases (a b : ℕ) (hb : 2≤b) :
    StrictAntiOn (G3 a b) (Set.Icc (x0 a b) 1) := by
  unfold G3 x0
  rw [add_comm (2*2^a:ℝ)]
  exact splitH_decreases (dm_pos b hb) (by positivity)

theorem x0_identity (a b : ℕ) (hb : 2≤b) :
    1-x0 a b = 2*2^a/(M3 a b) := by
  have hu := dm_pos b hb
  have hM : (0:ℝ)<M3 a b := by exact_mod_cast M3_pos a b
  have hden : (2:ℝ)*2^a+(2^b-2) = M3 a b := by rw [cast_M3]; ring
  rw [x0,hden]
  field_simp
  rw [cast_M3]
  ring

noncomputable def rootfun (b : ℕ) (x : ℝ) : ℝ :=
  F3 b x - b*((1-x)*Real.log 2/2)

theorem root_exists_unique (a b : ℕ) (ha : 0<a) (hb : 2≤b)
    (hfail : ¬ threeCondition a b) :
    ∃! x : ℝ, x0 a b < x ∧ x < xm b ∧ rootfun b x = 0 := by
  have hX := x0_xm a b ha hb
  have hM : (0:ℝ)<M3 a b := by exact_mod_cast M3_pos a b
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : rootfun b (x0 a b) < 0 := by
    have hG := x0_peak a b hb
    rw [G3_eq,x0_identity a b hb] at hG
    unfold rootfun
    rw [x0_identity a b hb]
    have hbad : (M3 a b:ℝ)*Real.log (M3 a b) < (2:ℝ)^a*T3 a b*Real.log 2 := lt_of_not_ge hfail
    have hE : F3 b (x0 a b) - b*(2*2^a/(M3 a b)*Real.log 2/2) =
        Real.log (M3 a b) - ((2:ℝ)^a*T3 a b*Real.log 2)/M3 a b := by
      rw [← hG]
      unfold T3
      push_cast
      ring
    rw [hE]
    have hh : Real.log (M3 a b) < ((2:ℝ)^a*T3 a b*Real.log 2)/M3 a b := by
      apply (lt_div_iff₀ hM).mpr
      simpa only [mul_comm] using hbad
    linarith
  have hhi : 0 < rootfun b (xm b) := by
    unfold rootfun
    rw [xm_peak b hb]
    have hbR : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
    have hxm : 0 < xm b := hX.1.trans hX.2.1
    have hh : b*((1-xm b)*Real.log 2/2) < b*Real.log 2 := by
      apply mul_lt_mul_of_pos_left _ hbR
      nlinarith [mul_pos hxm hL]
    linarith
  have hcont : Continuous (rootfun b) := by
    unfold rootfun F3
    exact (splitH_continuous _ _).sub (by fun_prop)
  have hm := intermediate_value_Icc hX.2.1.le hcont.continuousOn ⟨hlo.le,hhi.le⟩
  obtain ⟨x,hx,hfx⟩ := hm
  have hx0 : x0 a b < x := by
    rcases eq_or_lt_of_le hx.1 with h|h
    · rw [← h] at hfx; linarith
    · exact h
  have hxm : x < xm b := by
    rcases eq_or_lt_of_le hx.2 with h|h
    · rw [h] at hfx; linarith
    · exact h
  refine ⟨x,⟨hx0,hxm,hfx⟩,?_⟩
  intro y hy
  have hm : StrictMonoOn (rootfun b) (Set.Icc (x0 a b) (xm b)) := by
    intro z hz w hw hzw
    have hF := F3_increases b hb
      ⟨hX.1.le.trans hz.1,hz.2⟩ ⟨hX.1.le.trans hw.1,hw.2⟩ hzw
    have hbR : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
    have hg : b*((1-w)*Real.log 2/2) < b*((1-z)*Real.log 2/2) := by
      apply mul_lt_mul_of_pos_left _ hbR
      nlinarith [mul_pos (sub_pos.mpr hzw) hL]
    unfold rootfun
    linarith
  apply hm.injOn ⟨hy.1.le,hy.2.1.le⟩ hx
  rw [hy.2.2,hfx]

theorem unbalanced_threshold (a b : ℕ) (hb : 0<b) (hab : b≤a)
    (hfail : ¬ threeCondition a b) (submod : ShannonSubmodular (n3 a b))
    (splitBound : ShannonSplitBound) :
    ∃! x : ℝ, x0 a b < x ∧ x < xm b ∧ rootfun b x = 0 ∧
      variationalThreshold (n3 a b) = (1-x)*Real.log 2/2 := by
  have ha : 0<a := by omega
  have hb' : 2≤b := by
    by_contra hn
    apply hfail
    rw [three_classification a b hb hab]
    exact Or.inl (by omega)
  obtain ⟨x,hx,huniq⟩ := root_exists_unique a b ha hb' hfail
  have hX := x0_xm a b ha hb'
  have hxpos : 0<x := hX.1.trans hx.1
  have hxlt : x<1 := hx.2.1.trans hX.2.2
  let k := (1-x)*Real.log 2/2
  have hroot : F3 b x = b*k := by
    have hh := hx.2.2
    unfold rootfun at hh
    dsimp [k]
    linarith
  have hG : G3 a b x = T3 a b*k := by
    rw [G3_eq,hroot,T3]
    dsimp [k]
    push_cast
    ring
  have hg : IsGreatest {t | feasible (n3 a b) t} k := by
    constructor
    · exact ⟨optLaw a b ha hb' x hxpos.le hxlt.le,
        optLaw_attains a b ha hb' x hxpos hxlt submod hroot⟩
    · intro t ht
      obtain ⟨p,hp⟩ := ht
      let z := xMass a b p
      have hz0 : 0≤z := mass_nonneg _ _
      have hz1 : z≤1 := mass_le_one _ _
      have hbds := upper_bounds a b ha hb' splitBound p
      by_cases hzx : z ≤ x
      · have hF : F3 b z ≤ F3 b x :=
          (F3_increases b hb').monotoneOn ⟨hz0,hzx.trans hx.2.1.le⟩ ⟨hxpos.le,hx.2.1.le⟩ hzx
        have hmid := hp (whole (n3 a b) S1)
        rw [card_whole] at hmid
        simp [S1,n3] at hmid
        have hbound := hmid.trans (hbds.1.trans hF)
        rw [hroot] at hbound
        exact (mul_le_mul_iff_left₀ (show (0:ℝ)<b by exact_mod_cast hb)).mp
          (by simpa only [mul_comm] using hbound)
      · have hxz : x ≤ z := le_of_not_ge hzx
        have hG' : G3 a b z ≤ G3 a b x :=
          (G3_decreases a b hb').antitoneOn ⟨hx.1.le,hxlt.le⟩ ⟨hx.1.le.trans hxz,hz1⟩ hxz
        have hfull := hp (univ : Finset (Coord (n3 a b)))
        rw [card_univ,card_coord,total_n3] at hfull
        have hbound := hfull.trans (hbds.2.trans hG')
        rw [hG] at hbound
        exact (mul_le_mul_iff_left₀ (show (0:ℝ)<T3 a b by unfold T3; positivity)).mp
          (by simpa only [mul_comm] using hbound)
  refine ⟨x,⟨hx.1,hx.2.1,hx.2.2,hg.csSup_eq⟩,?_⟩
  intro y hy
  exact huniq y ⟨hy.1,hy.2.1,hy.2.2.1⟩

theorem three_uniform_threshold (a b : ℕ) (hb : 0<b) (hab : b≤a)
    (h : threeCondition a b) (submod : ShannonSubmodular (n3 a b))
    (hMax : ShannonMaxBound) :
    variationalThreshold (n3 a b) = Real.log (M3 a b)/T3 a b := by
  rw [threshold_of_balanced _ (n3_pos a b (by omega) hb) (by decide) hMax
    ((three_uniform_iff a b hb hab submod).2 h)]
  simp [kappa,count_n3,total_n3]

theorem three_unbalanced_strict (a b : ℕ) (hb : 0<b) (hab : b≤a)
    (hfail : ¬ threeCondition a b) (submod : ShannonSubmodular (n3 a b))
    (splitBound : ShannonSplitBound) :
    variationalThreshold (n3 a b) < Real.log (M3 a b)/T3 a b := by
  have ha : 0<a := by omega
  have hb' : 2≤b := by
    by_contra hn
    apply hfail
    rw [three_classification a b hb hab]
    exact Or.inl (by omega)
  obtain ⟨x,hx,_⟩ := unbalanced_threshold a b hb hab hfail submod splitBound
  have hX := x0_xm a b ha hb'
  have hg := G3_decreases a b hb'
    ⟨le_rfl, (hX.2.1.trans hX.2.2).le⟩
    ⟨hx.1.le, (hx.2.1.trans hX.2.2).le⟩ hx.1
  have hr := hx.2.2.1
  unfold rootfun at hr
  have he : G3 a b x = (1-x)*Real.log 2/2 * T3 a b := by
    rw [G3_eq,sub_eq_zero.mp hr,T3]
    push_cast
    ring
  rw [he,x0_peak a b hb'] at hg
  rw [hx.2.2.2]
  exact (lt_div_iff₀ (show (0:ℝ)<T3 a b by unfold T3; positivity)).mpr hg

/- Literal Q10.1 in the paper, using the published threshold
identification as an explicit theorem premise.  No assertion about
random-poset convergence is assumed beyond FRMTZ Thm 6.4. -/
theorem original_question10_1
    (cStar : ∀ (s : ℕ), (Fin s → ℕ) → ℝ)
    (source_formula : ∀ (s : ℕ) (n : Fin s → ℕ), 0<s → (∀ j, 0<n j) →
      cStar s n = variationalThreshold n)
    (submod : ∀ (s : ℕ) (n : Fin s → ℕ), ShannonSubmodular n)
    (hMax : ShannonMaxBound) (splitBound : ShannonSplitBound) :
    (∀ t : ℕ, 0<t → cStar 2 (fun _ => t) = Real.log (count (fun _ : Fin 2 => t)) /
      total (fun _ : Fin 2 => t)) ∧
    ¬ (∀ a b : ℕ, 0<b → b≤a → cStar 3 (n3 a b) =
      Real.log (count (n3 a b))/total (n3 a b)) := by
  constructor
  · intro t ht
    rw [source_formula 2 _ (by decide) (fun _ => ht)]
    exact threshold_of_balanced _ (fun _ => ht) (by decide) hMax
      (equal_layer_balanced 2 t (by decide) ht (submod _ _))
  · intro h
    have hc := h 6 3 (by decide) (by decide)
    rw [source_formula 3 _ (by decide) (n3_pos 6 3 (by decide) (by decide)),count_n3,total_n3] at hc
    have hfail : ¬ threeCondition 6 3 := by
      rw [three_classification 6 3 (by decide) (by decide)]
      norm_num [allowed]
    exact (ne_of_lt (three_unbalanced_strict 6 3 (by decide) (by decide) hfail (submod _ _) splitBound)) hc

/- FRMTZ Definition 7.6 and Remark 7.7: the actual threshold equals
log |A(P)| / |P| exactly when uniform shadow entropy satisfies all
constraints.  This published equivalence is the only bridge premise
for the general interval classification of uniform balance. -/
theorem source_uniform_interval_iff (hn : ∀ j, 0<n j) (hs : 0<s)
    (cStar : ℝ) (source_equivalence : cStar = kappa n ↔ UniformBalanced n)
    (submod : ShannonSubmodular n) :
    cStar = kappa n ↔ intervalCondition n :=
  source_equivalence.trans (uniform_interval_iff n hn hs submod)

theorem three_threshold_eq_iff_allowed (a b : ℕ) (hb : 0<b) (hab : b≤a)
    (submod : ShannonSubmodular (n3 a b)) (hMax : ShannonMaxBound)
    (splitBound : ShannonSplitBound) :
    variationalThreshold (n3 a b) = Real.log (M3 a b)/T3 a b ↔ allowed a b := by
  constructor
  · intro h
    by_contra hn
    have hc : ¬ threeCondition a b := fun hc => hn ((three_classification a b hb hab).mp hc)
    exact (ne_of_lt (three_unbalanced_strict a b hb hab hc submod splitBound)) h
  · intro h
    exact three_uniform_threshold a b hb hab ((three_classification a b hb hab).mpr h) submod hMax

theorem unbalanced_same_b (a a' b : ℕ) (hb : 0<b) (hab : b≤a) (hab' : b≤a')
    (hfail : ¬threeCondition a b) (hfail' : ¬threeCondition a' b)
    (submod : ShannonSubmodular (n3 a b)) (submod' : ShannonSubmodular (n3 a' b))
    (splitBound : ShannonSplitBound) :
    variationalThreshold (n3 a b) = variationalThreshold (n3 a' b) := by
  have ha : 0<a := by omega
  have ha' : 0<a' := by omega
  have hb' : 2≤b := by
    by_contra hn
    apply hfail
    rw [three_classification a b hb hab]
    exact Or.inl (by omega)
  obtain ⟨x,hx,_⟩ := unbalanced_threshold a b hb hab hfail submod splitBound
  obtain ⟨y,hy,_⟩ := unbalanced_threshold a' b hb hab' hfail' submod' splitBound
  have hx0 : 0<x := (x0_xm a b ha hb').1.trans hx.1
  have hy0 : 0<y := (x0_xm a' b ha' hb').1.trans hy.1
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hbR : (0:ℝ)<b := by exact_mod_cast hb
  have hmono : StrictMonoOn (rootfun b) (Set.Icc 0 (xm b)) := by
    intro z hz w hw hzw
    have hF := F3_increases b hb' hz hw hzw
    have hg : b*((1-w)*Real.log 2/2) < b*((1-z)*Real.log 2/2) := by
      apply mul_lt_mul_of_pos_left _ hbR
      nlinarith [mul_pos (sub_pos.mpr hzw) hl]
    unfold rootfun
    linarith
  have he : x=y := hmono.injOn ⟨hx0.le,hx.2.1.le⟩ ⟨hy0.le,hy.2.1.le⟩
    (hx.2.2.1.trans hy.2.2.1.symm)
  rw [hx.2.2.2,hy.2.2.2,he]

theorem intervalCondition_ratio (hn : ∀ j, 0<n j) (hs : 0<s) :
    intervalCondition n ↔
      ∀ I : Finset (Fin s), I.Nonempty → I ≠ univ → Consecutive I →
        (gapCount n I : ℝ) * Real.log (gapCount n I)/(∑ j ∈ I,(n j:ℝ)) ≤
           (count n : ℝ)*Real.log (count n)/total n := by
  have ht := total_pos n hn hs
  have hIpos (I : Finset (Fin s)) (hI : I.Nonempty) : 0 < ∑ j ∈ I,(n j:ℝ) := by
    exact sum_pos (fun j _ => by exact_mod_cast hn j) hI
  constructor
  · intro h I hI hP hC
    exact (div_le_div_iff₀ (hIpos I hI) ht).mpr (h I hI hP hC)
  · intro h I hI hP hC
    exact (div_le_div_iff₀ (hIpos I hI) ht).mp (h I hI hP hC)

end Layered


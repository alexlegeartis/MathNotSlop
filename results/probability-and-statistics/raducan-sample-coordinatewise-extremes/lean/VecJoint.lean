import LawCriterion
namespace RRRZ
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal
local instance (p : Prop) : Decidable p := Classical.propDecidable p
abbrev Vec (d : ℕ) := Fin d → ℝ
variable {d : ℕ} (μ : Measure (Vec d)) [IsProbabilityMeasure μ]
def up (x y : Vec d) : Prop := x≤y
def down (x y : Vec d) : Prop := y≤x
lemma up_meas : MeasurableSet (relSet (@up d)) := measurableSet_le measurable_fst measurable_snd
lemma down_meas : MeasurableSet (relSet (@down d)) := measurableSet_le measurable_snd measurable_fst
lemma vec_eq_meas : equalityMeas (α:=Vec d) := measurableSet_eq_fun measurable_fst measurable_snd
def leader (n : ℕ) := (iid μ n).real (win (@up d) n)
def antileader (n : ℕ) := (iid μ n).real (win (@down d) n)
def extremes (n : ℕ) := (iid μ n).real (win (@down d) n ∩ win (@up d) n)
def lowmass (j : Fin d) (w : ℝ) := μ.real {x | x j < w}
def highmass (j : Fin d) (w : ℝ) := μ.real {x | w < x j}
def active (j : Fin d) : Prop := ∃ w, 0<lowmass μ j w ∧ 0<highmass μ j w

lemma inactive_pair (j : Fin d) (hj : ¬ active μ j) :
    ∀ᵐ z : Vec d×Vec d ∂(μ.prod μ), z.1 j=z.2 j := by
  have H (q : ℚ) : ∀ᵐ z : Vec d×Vec d ∂(μ.prod μ),
    ¬ (z.1 j<(q:ℝ) ∧ (q:ℝ)<z.2 j) ∧ ¬(z.2 j<(q:ℝ) ∧ (q:ℝ)<z.1 j) := by
    have H0 : μ {x | x j<(q:ℝ)}=0 ∨ μ {x | (q:ℝ)<x j}=0 := by
      by_contra hn
      push_neg at hn
      exact hj ⟨q,by
        constructor
        · exact lt_of_le_of_ne measureReal_nonneg (Ne.symm (fun h => hn.1 ((measureReal_eq_zero_iff).1 h)))
        · exact lt_of_le_of_ne measureReal_nonneg (Ne.symm (fun h => hn.2 ((measureReal_eq_zero_iff).1 h)))⟩
    have E1 : (μ.prod μ) ({x : Vec d | x j<(q:ℝ)} ×ˢ {x : Vec d | (q:ℝ)<x j})=0 := by
      rw [Measure.prod_prod]
      rcases H0 with h|h <;> simp [h]
    have E2 : (μ.prod μ) ({x : Vec d | (q:ℝ)<x j} ×ˢ {x : Vec d | x j<(q:ℝ)})=0 := by
      rw [Measure.prod_prod]
      rcases H0 with h|h <;> simp [h]
    have A : ∀ᵐ z : Vec d×Vec d ∂(μ.prod μ), ¬(z.1 j<(q:ℝ) ∧ (q:ℝ)<z.2 j) := by
      rw [ae_iff]; simpa only [not_not] using (show (μ.prod μ) {z : Vec d×Vec d | z.1 j<(q:ℝ) ∧ (q:ℝ)<z.2 j}=0 from E1)
    have B : ∀ᵐ z : Vec d×Vec d ∂(μ.prod μ), ¬(z.2 j<(q:ℝ) ∧ (q:ℝ)<z.1 j) := by
      rw [ae_iff]; simp only [not_not]; rw [show {z : Vec d×Vec d | z.2 j<(q:ℝ) ∧ (q:ℝ)<z.1 j} = {x : Vec d | (q:ℝ)<x j} ×ˢ {x : Vec d | x j<(q:ℝ)} by ext z; simp [and_comm]]; exact E2
    filter_upwards [A,B] with z h1 h2 using ⟨h1,h2⟩
  filter_upwards [ae_all_iff.2 H] with z hz
  rcases lt_trichotomy (z.1 j) (z.2 j) with hh|hh|hh
  · obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn hh
    exact False.elim ((hz q).1 ⟨hq1,hq2⟩)
  · exact hh
  · obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn hh
    exact False.elim ((hz q).2 ⟨hq1,hq2⟩)

lemma all_inactive (h : ∀ j, ¬ active μ j) :
    ∀ᵐ z : Vec d×Vec d ∂(μ.prod μ), z.1=z.2 := by
  filter_upwards [ae_all_iff.2 (fun j => inactive_pair μ j (h j))] with z hz
  exact funext hz
lemma inactive_extremes (h : ∀ j, ¬ active μ j) (n : ℕ) :
    extremes μ (n+2) = 1 := by
  have H (i : Fin (n+2)) : ∀ᵐ z ∂iid μ (n+2), z i=z 0 := by
    by_cases hi : i=0
    · exact Eventually.of_forall (fun _ => by rw [hi])
    · exact (iid_pair_proj μ n i 0 (Ne.symm hi)).quasiMeasurePreserving.ae (all_inactive μ h)
  have he : ∀ᵐ z ∂iid μ (n+2), z∈win (@down d) (n+2) ∩ win (@up d) (n+2) := by
    filter_upwards [ae_all_iff.2 H] with z hz
    refine ⟨mem_iUnion.mpr ⟨0,fun j _ => ?_⟩,mem_iUnion.mpr ⟨0,fun j _ => ?_⟩⟩
    · change z 0≤z j; rw [hz j]
    · change z j≤z 0; rw [hz j]
  have E : (win (@down d) (n+2) ∩ win (@up d) (n+2) : Set (Fin (n+2) → Vec d)) =ᵐ[iid μ (n+2)] (univ : Set (Fin (n+2) → Vec d)) :=
    he.mono (fun z hz => propext (iff_true_intro hz))
  rw [extremes,measureReal_congr E,probReal_univ]

def rlow := relRank (markedMeasure μ) (markRel (@down d)) (mark_meas _ down_meas vec_eq_meas)
def rhigh := relRank (markedMeasure μ) (markRel (@up d)) (mark_meas _ up_meas vec_eq_meas)
lemma low_sep {j : Fin d} {w δ : ℝ} (h : δ < lowmass μ j w) (x : Vec d×ℝ) (hx : (rlow μ).r x≤δ) :
    x.1 j < w := by
  by_contra hh
  have A : {z : Vec d×ℝ | z.1 j<w} ⊆ (sect (markRel (@down d)) x)ᶜ := by
    intro z hz hmem
    exact hh (lt_of_le_of_lt (hmem.1 j) hz)
  have H := measureReal_mono (μ:=markedMeasure μ) A
  have E : (markedMeasure μ).real {z : Vec d×ℝ | z.1 j<w} = lowmass μ j w := by
    exact (measurePreserving_fst (μ:=μ) (ν:=unif)).measureReal_preimage (measurableSet_lt (measurable_pi_apply j) measurable_const).nullMeasurableSet
  rw [E,measureReal_compl (section_meas _ (mark_meas _ down_meas vec_eq_meas) x),probReal_univ] at H
  exact (not_lt_of_ge (H.trans hx)) h
lemma high_sep {j : Fin d} {w δ : ℝ} (h : δ < highmass μ j w) (x : Vec d×ℝ) (hx : (rhigh μ).r x≤δ) :
    w < x.1 j := by
  by_contra hh
  have A : {z : Vec d×ℝ | w<z.1 j} ⊆ (sect (markRel (@up d)) x)ᶜ := by
    intro z hz hmem
    exact hh (lt_of_lt_of_le hz (hmem.1 j))
  have H := measureReal_mono (μ:=markedMeasure μ) A
  have E : (markedMeasure μ).real {z : Vec d×ℝ | w<z.1 j} = highmass μ j w := by
    exact (measurePreserving_fst (μ:=μ) (ν:=unif)).measureReal_preimage (measurableSet_lt measurable_const (measurable_pi_apply j)).nullMeasurableSet
  rw [E,measureReal_compl (section_meas _ (mark_meas _ up_meas vec_eq_meas) x),probReal_univ] at H
  exact (not_lt_of_ge (H.trans hx)) h

lemma sep_uniform (ha : ∃ j,active μ j) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/4 ∧
    ∀ᵐ z : (Vec d×ℝ)×(Vec d×ℝ) ∂((markedMeasure μ).prod (markedMeasure μ)),
    (rlow μ).r z.1≤δ → (rhigh μ).r z.2≤δ → z∈cross (markRel (@down d)) (markRel (@up d)) := by
  classical
  let w (j : Fin d) : ℝ := if h : active μ j then Classical.choose h else 0
  have hw (j : Fin d) (h : active μ j) : 0<lowmass μ j (w j) ∧ 0<highmass μ j (w j) := by
    simpa [w,h] using Classical.choose_spec h
  let p (j : Fin d) : ℝ := if active μ j then min (lowmass μ j (w j)) (highmass μ j (w j)) else 1
  have hp (j : Fin d) : 0<p j := by
    by_cases hj : active μ j
    · simp [p,hj,(hw j hj).1,(hw j hj).2]
    · simp [p,hj]
  obtain ⟨j0,hj0⟩ := ha
  have hnon : (Finset.univ : Finset (Fin d)).Nonempty := ⟨j0,Finset.mem_univ _⟩
  obtain ⟨k,_,hk⟩ := Finset.univ.exists_min_image p hnon
  let δ := min (1/4) (p k/2)
  have hδ : 0<δ := lt_min (by norm_num) (by linarith [hp k])
  have hd : δ≤1/4 := min_le_left _ _
  have hδp (j : Fin d) : δ<p j := by
    have H := min_le_right (1/4:ℝ) (p k/2)
    have H2 := hk j (Finset.mem_univ _)
    linarith [hp k]
  have hinactive (j : Fin d) :
    ∀ᵐ z : (Vec d×ℝ)×(Vec d×ℝ) ∂((markedMeasure μ).prod (markedMeasure μ)),
      ¬active μ j → z.1.1 j=z.2.1 j := by
    by_cases h : active μ j
    · exact Eventually.of_forall (fun _ hh => False.elim (hh h))
    · have hp := (measurePreserving_fst (μ:=μ) (ν:=unif)).prod (measurePreserving_fst (μ:=μ) (ν:=unif))
      exact (hp.quasiMeasurePreserving.ae (inactive_pair μ j h)).mono (fun z H _ => H)
  refine ⟨δ,hδ,hd,?_⟩
  filter_upwards [ae_all_iff.2 hinactive] with z hz hL hU
  have hactive (j : Fin d) (h : active μ j) : z.1.1 j < z.2.1 j := by
    have hδm : δ<min (lowmass μ j (w j)) (highmass μ j (w j)) := by simpa [p,h] using hδp j
    exact (low_sep μ (hδm.trans_le (min_le_left _ _)) z.1 hL).trans
      (high_sep μ (hδm.trans_le (min_le_right _ _)) z.2 hU)
  have hle : z.1.1≤z.2.1 := fun j => by
    by_cases h : active μ j
    · exact (hactive j h).le
    · exact (hz j h).le
  have hne : z.1.1≠z.2.1 := fun he => (hactive j0 hj0).ne (congrFun he _)
  exact ⟨⟨hle,Or.inl hne.symm⟩,⟨hle,Or.inl hne⟩⟩

/-- All fixed vector laws, with atoms and ties allowed. -/
theorem vector_joint : ∃ δ : ℝ, 0<δ ∧ ∀ n : ℕ, 2≤n →
    leader μ n*antileader μ n - 73/(n:ℝ)-6*Real.exp (-(n:ℝ)*δ/2) ≤ extremes μ n := by
  by_cases h : ∃ j, active μ j
  · obtain ⟨δ,hδ,hd,hcross⟩ := sep_uniform μ h
    refine ⟨δ,hδ,?_⟩
    intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have H := actual_joint (markedMeasure μ) (markRel (@down d)) (markRel (@up d))
      (mark_meas _ down_meas vec_eq_meas) (mark_meas _ up_meas vec_eq_meas)
      (mark_asym (@down d) (fun x y h1 h2 => le_antisymm h2 h1)) (mark_asym (@up d) (fun x y h1 h2 => le_antisymm h1 h2))
      hδ.le hd hcross k
    rw [rel_moment_eq _ _ _ (mark_asym (@down d) (fun x y h1 h2 => le_antisymm h2 h1)) (k+1),
      rel_moment_eq _ _ _ (mark_asym (@up d) (fun x y h1 h2 => le_antisymm h1 h2)) (k+1),
      marked_win_real μ _ down_meas (fun _ => le_rfl),
      marked_win_real μ _ up_meas (fun _ => le_rfl),
      marked_both_real μ _ _ down_meas up_meas (fun _ => le_rfl) (fun _ => le_rfl)] at H
    simpa [leader,antileader,extremes,mul_comm] using H
  · push_neg at h
    refine ⟨1,by norm_num,?_⟩
    intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    rw [inactive_extremes μ h k]
    have h1 : leader μ (k+2)*antileader μ (k+2) ≤ 1 :=
      mul_le_one₀ measureReal_le_one measureReal_nonneg measureReal_le_one
    have h2 : 0≤73/((k+2:ℕ):ℝ) := by positivity
    have h3 : 0≤6*Real.exp (-((k+2:ℕ):ℝ)*1/2) := by positivity
    linarith

theorem vector_extremes (h1 : PositiveLower (leader μ)) (h2 : PositiveLower (antileader μ)) :
    PositiveLower (extremes μ) := by
  obtain ⟨δ,hδ,H⟩ := vector_joint μ
  obtain ⟨a,ha,N,hN⟩ := h1
  obtain ⟨b,hb,M,hM⟩ := h2
  have hprod : 0<a*b := mul_pos ha hb
  let B : ℝ := max (292/(a*b)) (48/(δ*(a*b)))
  refine ⟨a*b/2,by positivity, max N (max M (⌈B⌉₊+2)),?_⟩
  intro n hn
  have hn2 : 2≤n := by omega
  have hn0 : 0<(n:ℝ) := by positivity
  have Hn := H n hn2
  have Ha := hN n ((le_max_left _ _).trans hn)
  have Hb := hM n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have HP : a*b ≤ leader μ n * antileader μ n :=
    mul_le_mul Ha Hb hb.le (ha.le.trans Ha)
  have hB : B≤(n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈B⌉₊≤n by omega))
  have hB1 : 292/(a*b)≤(n:ℝ) := (le_max_left _ _).trans hB
  have hB2 : 48/(δ*(a*b))≤(n:ℝ) := (le_max_right _ _).trans hB
  have hsmall : 73/(n:ℝ) ≤ a*b/4 := by
    have hh := (div_le_iff₀ hprod).1 hB1
    apply (div_le_iff₀ hn0).2
    nlinarith
  have hsmall2 : 6*Real.exp (-(n:ℝ)*δ/2) ≤ a*b/4 := by
    rw [show -(n:ℝ)*δ/2 = -((n:ℝ)*δ/2) by ring,Real.exp_neg,←one_div]
    have hE := Real.add_one_le_exp ((n:ℝ)*δ/2)
    have HH := (div_le_iff₀ (mul_pos hδ hprod)).1 hB2
    have hT : 24≤Real.exp ((n:ℝ)*δ/2)*(a*b) := by nlinarith [mul_le_mul_of_nonneg_right hE hprod.le]
    rw [mul_one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    nlinarith
  linarith
end
end RRRZ
#print axioms RRRZ.vector_joint
#print axioms RRRZ.vector_extremes

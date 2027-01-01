import Base
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
namespace Barza
noncomputable section
def ht (n : ℕ) : ℝ := 2 ^ (n^2)
def cut (n : ℕ) : ℝ := ht n ^ 2
def stepAt (n : ℕ) (s : ℝ) : ℝ := if cut n < s then ht n else 0
def stair (s : ℝ) := 1 + ⨆ n, stepAt n s

lemma ht_pos (n : ℕ) : 0 < ht n := by unfold ht; positivity
lemma ht_mono : Monotone ht := by
  intro i j hij
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.pow_le_pow_left hij 2)
lemma cut_mono : Monotone cut := by
  intro i j hij
  exact pow_le_pow_left₀ (ht_pos i).le (ht_mono hij) 2
lemma step_bound (s : ℝ) (n : ℕ) : stepAt n s ≤ Real.sqrt s := by
  unfold stepAt
  split_ifs with h
  · exact Real.le_sqrt_of_sq_le h.le
  · exact Real.sqrt_nonneg _
lemma step_bdd (s : ℝ) : BddAbove (Set.range fun n => stepAt n s) :=
  ⟨Real.sqrt s, by rintro _ ⟨n,rfl⟩; exact step_bound s n⟩
lemma stair_meas : Measurable stair := by
  unfold stair
  refine measurable_const.add (Measurable.iSup fun n => ?_)
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const
lemma stair_upper (s : ℝ) : stair s ≤ 1 + Real.sqrt s :=
  add_le_add le_rfl (ciSup_le (step_bound s))
lemma stair_after (n : ℕ) {s : ℝ} (hs : cut n < s) : 1 + ht n ≤ stair s := by
  have h := le_ciSup (f := fun i => stepAt i s) (step_bdd s) n
  exact add_le_add le_rfl (by simpa only [stepAt, if_pos hs] using h)
lemma stair_before (n : ℕ) {s : ℝ} (hs : s ≤ cut (n+1)) : stair s ≤ 1 + ht n := by
  unfold stair
  refine add_le_add le_rfl (ciSup_le fun i => ?_)
  unfold stepAt
  split_ifs with h
  · exact ht_mono (by by_contra hn; exact (not_lt_of_ge (hs.trans (cut_mono (by omega : n+1 ≤ i)))) h)
  · exact (ht_pos n).le
lemma stair_growth (n : ℕ) :
    (2:ℝ)^n ≤ ht (n+1) / (1 + ht n) := by
  have ho : 1 ≤ ht n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  rw [le_div_iff₀ (by linarith : 0 < 1 + ht n)]
  calc
    _ ≤ (2:ℝ)^n * (2 * ht n) := by gcongr; linarith
    _ = (2:ℝ)^(n + (1 + n^2)) := by unfold ht; rw [pow_add, pow_add, pow_one]
    _ ≤ ht (n+1) := by
      unfold ht
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith
end
end Barza
open MeasureTheory Set
open scoped ENNReal
namespace Barza
noncomputable section
def primE (t : ℝ) : ℝ≥0∞ := ∫⁻ s in Ioo 0 t, ENNReal.ofReal (stair s)
lemma primE_le (t b : ℝ) (h : ∀ s ∈ Ioo 0 t, stair s ≤ b) :
    primE t ≤ ENNReal.ofReal b * ENNReal.ofReal t := by
  calc
    _ ≤ ∫⁻ _ in Ioo 0 t, ENNReal.ofReal b :=
      setLIntegral_mono' measurableSet_Ioo (fun s hs => ENNReal.ofReal_le_ofReal (h s hs))
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
lemma primE_fin (t : ℝ) : primE t ≠ ∞ := by
  apply ne_of_lt
  exact lt_of_le_of_lt (primE_le t (1 + Real.sqrt t) fun s hs =>
    (stair_upper s).trans (add_le_add le_rfl (Real.sqrt_le_sqrt hs.2.le)))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
lemma prim_before (n : ℕ) :
    (primE (cut (n+1))).toReal ≤ (1 + ht n) * cut (n+1) := by
  have h := primE_le (cut (n+1)) (1 + ht n) fun _ hs => stair_before n hs.2.le
  have hp := ht_pos n
  have hc : 0 ≤ cut (n+1) := sq_nonneg _
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    ENNReal.toReal_ofReal (show 0 ≤ 1 + ht n by linarith)] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h
lemma prim_after (n : ℕ) :
    ht n * cut n ≤ (primE (2 * cut n)).toReal := by
  have hc : 0 < cut n := pow_pos (ht_pos n) _
  have h : ENNReal.ofReal (ht n) * ENNReal.ofReal (cut n) ≤ primE (2 * cut n) := by
    calc
      _ = ∫⁻ _ in Ioo (cut n) (2 * cut n), ENNReal.ofReal (ht n) := by
        rw [setLIntegral_const, Real.volume_Ioo, show 2 * cut n - cut n = cut n by ring]
      _ ≤ ∫⁻ s in Ioo (cut n) (2 * cut n), ENNReal.ofReal (stair s) :=
        setLIntegral_mono' measurableSet_Ioo fun s hs =>
          ENNReal.ofReal_le_ofReal (by linarith [stair_after n hs.1])
      _ ≤ primE (2 * cut n) := lintegral_mono_set fun s hs => ⟨hc.trans hs.1, hs.2⟩
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal (ht_pos n).le] using ENNReal.toReal_mono (primE_fin _) h
theorem prim_no_doubling (C : ℝ) (hC : 0 ≤ C) :
    ∃ t : ℝ, 0 < t ∧ C * (primE t).toReal < (primE (2*t)).toReal := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C (show (1:ℝ) < 2 by norm_num)
  have hc : 0 < cut (n+1) := pow_pos (ht_pos _) _
  have h := (lt_div_iff₀ (show 0 < 1 + ht n by linarith [ht_pos n])).mp
    (hn.trans_le (stair_growth n))
  refine ⟨cut (n+1), hc, ?_⟩
  calc
    _ ≤ C * ((1 + ht n) * cut (n+1)) := mul_le_mul_of_nonneg_left (prim_before n) hC
    _ = C * (1 + ht n) * cut (n+1) := (mul_assoc _ _ _).symm
    _ < ht (n+1) * cut (n+1) := mul_lt_mul_of_pos_right h hc
    _ ≤ _ := prim_after _
end
end Barza
open MeasureTheory Set
open scoped ENNReal
namespace Barza
noncomputable section
def primV (t : ℝ) : ℝ≥0∞ := ∫⁻ s in Ioo 0 t, ENNReal.ofReal (stair (s/2))
lemma primV_double (t : ℝ) : primV (2*t) = 2 * primE t := by
  let g : ℝ → ℝ := fun x => (1/2:ℝ)*x
  have hg : Measurable g := measurable_const.mul measurable_id
  have hm : Measure.map g (volume : Measure ℝ) = (2 : ℝ≥0∞) • (volume : Measure ℝ) := by
    unfold g
    rw [Real.map_volume_mul_left (by norm_num : (1/2:ℝ) ≠ 0)]
    norm_num
  have hpre : g ⁻¹' Ioo 0 t = Ioo 0 (2*t) := by
    ext x
    simp only [mem_preimage, mem_Ioo, g]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  have h := setLIntegral_map (μ := (volume : Measure ℝ)) (s := Ioo 0 t)
    measurableSet_Ioo stair_meas.ennreal_ofReal hg
  rw [hpre, hm, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at h
  have he : g = fun x => x/2 := by funext x; unfold g; ring
  rw [he] at h
  exact h.symm

theorem no_angular_bound (C : ℝ) (hc : 0 ≤ C) :
    ∃ t : ℝ, 0 < t ∧ C * (primV t).toReal < (primE t).toReal := by
  obtain ⟨t,ht,h⟩ := prim_no_doubling (C*2) (by positivity)
  refine ⟨2*t, by positivity, ?_⟩
  rw [primV_double, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← mul_assoc]
  exact h
end
end Barza
open MeasureTheory Set
open scoped ENNReal
namespace Barza
noncomputable section
lemma stair_one (s : ℝ) : 1 ≤ stair s := by
  have ha : 0 ≤ stepAt 0 s := by
    unfold stepAt
    split_ifs
    · exact (ht_pos 0).le
    · exact le_rfl
  have hb := le_ciSup (f := fun i => stepAt i s) (step_bdd s) 0
  exact le_add_of_nonneg_right (ha.trans hb)
lemma primV_fin (t : ℝ) : primV t ≠ ∞ := by
  have h := primV_double (t/2)
  rw [show 2*(t/2) = t by ring] at h
  rw [h]
  exact ENNReal.mul_ne_top (by norm_num) (primE_fin _)
lemma primV_lower {t : ℝ} (ht : 0 < t) : t ≤ (primV t).toReal := by
  have h : ENNReal.ofReal t ≤ primV t := by
    calc
      _ = ∫⁻ _ in Ioo 0 t, ENNReal.ofReal 1 := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ primV t := setLIntegral_mono' measurableSet_Ioo fun s _ =>
        ENNReal.ofReal_le_ofReal (stair_one (s/2))
  simpa only [ENNReal.toReal_ofReal ht.le] using ENNReal.toReal_mono (primV_fin t) h
theorem angular_ratio_unbounded (C : ℝ) :
    ∃ t : ℝ, 0 < t ∧ C < (primE t).toReal / (primV t).toReal := by
  obtain ⟨t,ht,h⟩ := no_angular_bound (max C 0) (le_max_right _ _)
  exact ⟨t, ht, lt_of_le_of_lt (le_max_left _ _) ((lt_div_iff₀ (ht.trans_le (primV_lower ht))).mpr h)⟩
end
end Barza

module

public import Clock
public import Variation

@[expose] public section

/-! Length and energy have the same infimum after squaring. The statement
also allows weights depending on winding, to treat the stable quantity. -/
noncomputable section
open Set Real intervalIntegral
namespace Katz
variable {m d : ℕ} {G : Model m d} {g : State m d → ℝ}

def State.rescale (x : State m d) (a : ℝ) : State m d :=
  { x with dz := fun j ↦ a • x.dz j, dw := fun j ↦ a * x.dw j, v := a * x.v }

/-- Properties needed of a squared speed on the lifted curves. -/
structure SpeedForm (G : Model m d) (g : State m d → ℝ) : Prop where
  cont : ∀ c : Lift G, ContinuousOn (fun s ↦ g (c.state s)) (Icc 0 1)
  pos : ∀ (c : Lift G) s, s ∈ Icc (0 : ℝ) 1 → 0 ≤ g (c.state s)
  hom : ∀ (c : Lift G) s, s ∈ Icc (0 : ℝ) 1 → ∀ a : ℝ,
    g ((c.state s).rescale a) = a^2 * g (c.state s)

def length (g : State m d → ℝ) (c : Lift G) :=
  ∫ s in (0 : ℝ)..1, √(g (c.state s))

def sys (G : Model m d) (g : State m d → ℝ) := ⨅ c : Lift G, length g c

lemma length_nonneg (g : State m d → ℝ) (c : Lift G) : 0 ≤ length g c :=
  integral_nonneg zero_le_one (fun _ _ ↦ sqrt_nonneg _)

theorem length_sq_le (h : SpeedForm G g) (c : Lift G) :
    length g c ^ 2 ≤ energy g c := by
  let v s := √(g (c.state s))
  let L := length g c
  have hv : ContinuousOn v (Icc 0 1) := (h.cont c).sqrt
  have hi : IntervalIntegrable (fun s ↦ (2*L)*v s) MeasureTheory.volume 0 1 :=
    (continuousOn_const.mul hv).intervalIntegrable_of_Icc zero_le_one
  have he := integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (hi.sub (intervalIntegrable_const (c := L^2)))
    ((h.cont c).intervalIntegrable_of_Icc zero_le_one)
    (fun s hs ↦ by
      have ht : v s ^ 2 = g (c.state s) := sq_sqrt (h.pos _ _ hs)
      nlinarith only [ht, sq_nonneg (v s - L)])
  rw [integral_sub hi intervalIntegrable_const, integral_const_mul, integral_const,
    sub_zero, one_smul] at he
  change 2*L*L - L^2 ≤ energy g c at he
  change L^2 ≤ _
  linarith

theorem reparam_energy (h : SpeedForm G g) (c : Lift G) {ε : ℝ} (he : 0 < ε) :
    ∃ r : Clock, energy g (c.change r) ≤ (length g c + ε)^2 := by
  let x := fun s ↦ (projIcc (0 : ℝ) 1 zero_le_one s).val
  let v := fun s ↦ √(g (c.state (x s)))
  have hv : Continuous v := (h.cont c).sqrt.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun s ↦ (projIcc _ _ zero_le_one s).property)
  have hn (s) : 0 ≤ v s := sqrt_nonneg _
  have hx (s) (hs : s ∈ Icc (0 : ℝ) 1) : x s = s := by simp [x, projIcc_of_mem _ hs]
  have hi : (∫ s in (0 : ℝ)..1, v s) = length g c := by
    apply integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun s hs ↦ by simp only [v, hx s hs]
  obtain ⟨r,hr⟩ := regular_clock hv hn he
  simp only [hi] at hr
  refine ⟨r, ?_⟩
  have hb (s) (hs : s ∈ Icc (0 : ℝ) 1) :
      g ((c.change r).state s) ≤ (length g c + ε)^2 := by
    have ht := r.maps hs
    have ht' : v (r.f s)^2 = g (c.state (r.f s)) := by
      simp only [v, hx _ ht, sq_sqrt (h.pos _ _ ht)]
    change g ((c.state (r.f s)).rescale (r.d s)) ≤ _
    rw [h.hom _ _ ht, ← ht', ← mul_pow, hr]
    have hp := hn (r.f s)
    have hl := length_nonneg g c
    have hd := add_pos_of_nonneg_of_pos hp he
    apply pow_le_pow_left₀ (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) (by positivity)
  simpa only [energy, integral_const, sub_zero, one_smul] using integral_mono_on
    (μ := MeasureTheory.volume) zero_le_one ((h.cont (c.change r)).intervalIntegrable_of_Icc
      zero_le_one) intervalIntegrable_const hb

theorem weighted_length (h : SpeedForm G g) (w : ℤ → ℝ) (hw : ∀ k, k ≠ 0 → 0 < w k) :
    (⨅ c : Lift G, length g c / w c.k) =
      √(⨅ c : Lift G, energy g c / (w c.k)^2) := by
  let l (c : Lift G) := length g c / w c.k
  let e (c : Lift G) := energy g c / (w c.k)^2
  have hn (c : Lift G) : 0 ≤ l c := div_nonneg (length_nonneg g c) (hw _ c.nz).le
  have lb : BddBelow (range l) := ⟨0, by rintro _ ⟨c, rfl⟩; exact hn c⟩
  have en (c : Lift G) : 0 ≤ e c :=
    div_nonneg ((sq_nonneg _).trans (length_sq_le h c)) (sq_nonneg _)
  have eb : BddBelow (range e) := ⟨0, by rintro _ ⟨c, rfl⟩; exact en c⟩
  apply le_antisymm
  · refine le_sqrt_of_sq_le (le_ciInf fun c ↦ ?_)
    refine (pow_le_pow_left₀ (le_ciInf hn) (ciInf_le lb c) 2).trans ?_
    unfold l
    rw [div_pow]
    exact div_le_div_of_nonneg_right (length_sq_le h c) (sq_nonneg _)
  · refine le_ciInf fun c ↦ (le_div_iff₀ (hw _ c.nz)).mpr (le_of_forall_pos_le_add ?_)
    intro ε he
    obtain ⟨r, hr⟩ := reparam_energy h c he
    have ht := ciInf_le eb (c.change r)
    have hs : (⨅ c : Lift G, e c) * (w c.k)^2 ≤ (length g c + ε)^2 :=
      ((le_div_iff₀ (sq_pos_of_pos (hw _ c.nz))).mp ht).trans hr
    have hw' := hw _ c.nz
    have hl := length_nonneg g c
    have hh := sqrt_le_sqrt hs
    rwa [sqrt_mul (le_ciInf en), sqrt_sq hw'.le, sqrt_sq (by positivity)] at hh

theorem sys_sq (h : SpeedForm G g) : sys G g ^ 2 = least (G := G) (energy g) := by
  have h' : sys G g = √(least (G := G) (energy g)) := by
    simpa [sys, least] using weighted_length h (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
  rw [h', sq_sqrt]
  exact le_ciInf fun c ↦ (sq_nonneg _).trans (length_sq_le h c)

end Katz

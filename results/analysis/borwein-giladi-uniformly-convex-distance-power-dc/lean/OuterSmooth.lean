import SmoothMax
import Mathlib.Analysis.SpecialFunctions.Sqrt
open Set Filter Topology
open scoped ContDiff
namespace BG
noncomputable section

def IsNormFn {X : Type*} [AddCommGroup X] [Module ℝ X] (N : X→ℝ) : Prop :=
  (∀ x, 0≤N x) ∧ (∀ x, N x=0 ↔ x=0) ∧
  (∀ (t : ℝ) (x : X), N (t•x) = |t| * N x) ∧ (∀ x y, N (x+y)≤N x+N y)

def SmoothFn {X : Type*} [AddCommGroup X] [Module ℝ X] (N : X→ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ u v : X, N u=1 → N v<δ →
    N (u+v)+N (u-v)-2≤ε*N v

lemma outer_def_pos (D : MaxData) {a b : ℝ} (hb : b≠0) :
    outer D a b = Real.sqrt (a^2+(|b| * D.phi (|a| / |b|))^2) := by
  simp [outer,mix,eu2,abs_ne_zero.mpr hb,sq_abs]
lemma outer_left_eq (D : MaxData) {a b : ℝ} (h : (105/100)* |b| ≤ |a|) :
    outer D a b=Real.sqrt (a^2+a^2) := by
  rw [outer,mix_left D (abs_nonneg _) h]; simp [eu2,sq_abs]
lemma outer_right_eq (D : MaxData) {a b : ℝ} (h : |a| ≤ (101/100)* |b|) :
    outer D a b=Real.sqrt (a^2+((103/100)*b)^2) := by
  rw [outer,mix_right D (abs_nonneg _) (abs_nonneg _) h]
  simp [eu2,sq_abs,mul_pow]
lemma outer_pos (D : MaxData) {a b : ℝ} (hne : a≠0 ∨ b≠0) : 0<outer D a b := by
  rcases hne with ha|hb
  · exact (abs_pos.mpr ha).trans_le (outer_ge_left D a b)
  · have hh := (mix_ge D (abs_nonneg a) (abs_nonneg b)).2
    have hh' : 0<mix D |a| |b| := (mul_pos (by norm_num) (abs_pos.mpr hb)).trans_le hh
    unfold outer eu2
    exact Real.sqrt_pos.2 (by positivity)
theorem outer_norm (D : MaxData) : IsNormFn (fun z : ℝ×ℝ => outer D z.1 z.2) := by
  refine ⟨fun z=>outer_nonneg D z.1 z.2,?_ ,?_ ,?_⟩
  · rintro ⟨a,b⟩
    constructor
    · intro he
      by_cases ha : a=0
      · by_cases hb : b=0
        · simp [ha,hb]
        · exact False.elim ((outer_pos D (Or.inr hb)).ne' he)
      · exact False.elim ((outer_pos D (Or.inl ha)).ne' he)
    · intro he
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      simp only [Prod.fst_zero,Prod.snd_zero] at ha hb
      simp [ha,hb,outer_zero]
  · rintro t ⟨a,b⟩
    exact outer_hom D t a b
  · rintro ⟨a,b⟩ ⟨c,d⟩
    exact outer_add D a b c d

lemma local_abs_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X→ℝ} {x : X} (hf : ContDiffAt ℝ ∞ f x) (h : f x≠0) :
    ContDiffAt ℝ ∞ (fun w=> |f w|) x := by
  rcases lt_or_gt_of_ne h with hn|hp
  · apply hf.neg.congr_of_eventuallyEq
    have H := hf.continuousAt.eventually_lt continuousAt_const hn
    exact H.mono fun w hw=>abs_of_neg hw
  · apply hf.congr_of_eventuallyEq
    have H := continuousAt_const.eventually_lt hf.continuousAt hp
    exact H.mono fun w hw=>abs_of_pos hw

theorem outer_smooth (D : MaxData) {z : ℝ×ℝ} (hz : z≠0) :
    ContDiffAt ℝ ∞ (fun w : ℝ×ℝ => outer D w.1 w.2) z := by
  by_cases hb : z.2=0
  · have ha : z.1≠0 := by
      intro he; exact hz (Prod.ext he hb)
    have hlt : (105/100:ℝ)* |z.2| < |z.1| := by simp [hb,abs_pos.mpr ha]
    have hev : ∀ᶠ w : ℝ×ℝ in 𝓝 z, (105/100:ℝ)* |w.2| < |w.1| :=
      ((continuous_const.mul (continuous_abs.comp continuous_snd)).continuousAt).eventually_lt
        ((continuous_abs.comp continuous_fst).continuousAt) hlt
    have hs : ContDiffAt ℝ ∞ (fun w : ℝ×ℝ=>Real.sqrt (w.1^2+w.1^2)) z := by
      apply ContDiffAt.sqrt (by fun_prop)
      exact ne_of_gt (by positivity [sq_pos_of_ne_zero ha])
    apply hs.congr_of_eventuallyEq
    exact hev.mono fun w hw=>outer_left_eq D hw.le
  by_cases ha : z.1=0
  · have hlt : |z.1| < (101/100:ℝ)* |z.2| := by simp [ha,abs_pos.mpr hb]
    have hev : ∀ᶠ w : ℝ×ℝ in 𝓝 z, |w.1| < (101/100:ℝ)* |w.2| :=
      ((continuous_abs.comp continuous_fst).continuousAt).eventually_lt
        ((continuous_const.mul (continuous_abs.comp continuous_snd)).continuousAt) hlt
    have hs : ContDiffAt ℝ ∞ (fun w : ℝ×ℝ=>Real.sqrt (w.1^2+((103/100)*w.2)^2)) z := by
      apply ContDiffAt.sqrt (by fun_prop)
      exact ne_of_gt (by positivity [sq_pos_of_ne_zero (mul_ne_zero (by norm_num : (103/100:ℝ)≠0) hb)])
    apply hs.congr_of_eventuallyEq
    exact hev.mono fun w hw=>outer_right_eq D hw.le
  have he : ContDiffAt ℝ ∞ (fun w : ℝ×ℝ => |w.1| / |w.2|) z :=
    (local_abs_smooth contDiff_fst.contDiffAt ha).div (local_abs_smooth contDiff_snd.contDiffAt hb) (abs_ne_zero.mpr hb)
  have hm := (local_abs_smooth contDiff_snd.contDiffAt hb).mul (D.smooth.contDiffAt.comp z he)
  have hsum : ContDiffAt ℝ ∞ (fun w : ℝ×ℝ => w.1^2+(|w.2| * D.phi (|w.1| / |w.2|))^2) z :=
    (contDiff_fst.contDiffAt.pow 2).add (hm.pow 2)
  have hsumpos : 0<z.1^2+(|z.2| * D.phi (|z.1| / |z.2|))^2 := by
    have h := sq_pos_of_ne_zero ha
    positivity
  apply (hsum.sqrt hsumpos.ne').congr_of_eventuallyEq
  have hev : ∀ᶠ w : ℝ×ℝ in 𝓝 z, w.2≠0 := (continuous_snd.continuousAt.eventually_ne hb)
  exact hev.mono fun w hw=>outer_def_pos D hw

/-- Mitani--Oshiro--Saito, Smoothness of ψ-direct sums of Banach spaces
    (2005), Theorem 6.4, and real absolute norm version (rescale axes).
    This is generic in the scalar outer norm and both Banach spaces. -/
def AbsoluteSumInput : Prop :=
  ∀ (G : ℝ×ℝ→ℝ), IsNormFn G →
    (∀ a b : ℝ, G (|a|,|b|)=G (a,b)) →
    (∀ z≠0, ContDiffAt ℝ 1 G z) →
    ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
      UniformSmooth X → UniformSmooth Y →
      SmoothFn (fun z : X×Y => G (‖z.1‖,‖z.2‖))

end
end BG

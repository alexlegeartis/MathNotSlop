import Expect
import Reveal
import Mathlib.Analysis.SpecialFunctions.Sqrt
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

theorem mean_le_square (p : DLaw ℕ) : meanE p≤squareTail p 0 := by
  unfold meanE squareTail
  apply ENNReal.tsum_le_tsum
  intro k
  simp only [Nat.zero_le,if_true]
  apply mul_le_mul_left
  exact_mod_cast (show k≤k^2 by simpa [pow_two] using Nat.le_mul_self k)

theorem mean_ne_top (p : DLaw ℕ) (h : squareTail p 0≠⊤) : meanE p≠⊤ := ne_top_of_le_ne_top h (mean_le_square p)

theorem mean_expect (p : DLaw ℕ) : expect p (fun k : ℕ => (k:ℝ≥0∞))=meanE p := by
  unfold expect meanE
  apply tsum_congr; intro k; ring

theorem square_expect (p : DLaw ℕ) : expect p (fun k : ℕ => (k:ℝ≥0∞)^2)=squareTail p 0 := by
  unfold expect squareTail
  apply tsum_congr; intro k; simp [mul_comm]

theorem mean_square_bound (p : DLaw ℕ) (h : squareTail p 0≠⊤) : (meanR p)^2≤(squareTail p 0).toReal := by
  let μ := meanR p
  have μ0 : 0≤μ := ENNReal.toReal_nonneg
  have H (k : ℕ) : ENNReal.ofReal (2*μ)*(k:ℝ≥0∞)≤(k:ℝ≥0∞)^2+ENNReal.ofReal (μ^2) := by
    have E : 2*μ*(k:ℝ)≤(k:ℝ)^2+μ^2 := by nlinarith [sq_nonneg ((k:ℝ)-μ)]
    have E' := ENNReal.ofReal_le_ofReal E
    simpa [ENNReal.ofReal_mul (by positivity : 0≤2*μ),ENNReal.ofReal_add (by positivity : 0≤(k:ℝ)^2) (sq_nonneg μ)] using E'
  have I := expect_mono p H
  rw [expect_mul_const,mean_expect,expect_add,square_expect,expect_const] at I
  have R := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h,ENNReal.ofReal_ne_top⟩) I
  rw [ENNReal.toReal_mul,ENNReal.toReal_add h ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity : 0≤2*μ),ENNReal.toReal_ofReal (sq_nonneg μ)] at R
  change 2*μ*μ≤(squareTail p 0).toReal+μ^2 at R
  nlinarith

theorem revelation_high_le {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (k : ℕ) :
    a*s.high k≤p k := by rw [s.mixture]; exact le_add_self
theorem revelation_low_le {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (k : ℕ) :
    (1-a)*s.low k≤p k := by rw [s.mixture]; exact le_self_add

theorem low_square_bound {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (H : ℕ) :
    (1-a)*squareTail s.low H≤squareTail p H := by
  unfold squareTail
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  by_cases hk:H≤k
  · simp only [hk,if_true]
    calc
      _ = (k:ℝ≥0∞)^2*((1-a)*s.low k) := by ac_rfl
      _ ≤ _ := mul_le_mul_right (revelation_low_le s k) _
  · simp [hk]

theorem high_square_bound {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (H : ℕ) (hH : H≤s.cutoff) :
    a*squareTail s.high 0≤squareTail p H := by
  unfold squareTail
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  by_cases hk:H≤k
  · simp only [Nat.zero_le,if_true,hk]
    calc
      _ = (k:ℝ≥0∞)^2*(a*s.high k) := by ac_rfl
      _ ≤ _ := mul_le_mul_right (revelation_high_le s k) _
  · have H' : k<s.cutoff := (lt_of_not_ge hk).trans_le hH
    simp [hk,s.high_support _ H']

theorem low_square_ne_top {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (h : squareTail p 0≠⊤) :
    squareTail s.low 0≠⊤ := by
  intro ht
  have H := low_square_bound s 0
  rw [ht,ENNReal.mul_top (tsub_pos_of_lt s.lt_one).ne'] at H
  exact h (top_le_iff.mp H)

theorem high_square_ne_top {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (h : squareTail p 0≠⊤) :
    squareTail s.high 0≠⊤ := by
  intro ht
  have H := high_square_bound s 0 (Nat.zero_le _)
  rw [ht,ENNReal.mul_top s.pos.ne'] at H
  exact h (top_le_iff.mp H)

theorem mixture_mean {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) :
    meanE p=(1-a)*meanE s.low+a*meanE s.high := by
  unfold meanE
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
  apply tsum_congr; intro k
  rw [s.mixture,mul_add]
  congr 1 <;> ac_rfl

theorem mixture_mean_real {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (h : squareTail p 0≠⊤) :
    meanR p=(1-a.toReal)*meanR s.low+a.toReal*meanR s.high := by
  have hl := mean_ne_top s.low (low_square_ne_top s h)
  have hh := mean_ne_top s.high (high_square_ne_top s h)
  have ha := ne_top_of_lt s.lt_one
  have H := congrArg ENNReal.toReal (mixture_mean s)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) hl) (ENNReal.mul_ne_top ha hh),
      ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_sub_of_le s.lt_one.le ENNReal.one_ne_top,ENNReal.toReal_one] at H
  exact H

theorem low_point_close {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (k : ℕ) :
    |(s.low k).toReal-(p k).toReal|≤a.toReal := by
  have H := congrArg ENNReal.toReal (s.mixture k)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) (s.low.ne_top _))
     (ENNReal.mul_ne_top (ne_top_of_lt s.lt_one) (s.high.ne_top _)),
     ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_sub_of_le s.lt_one.le ENNReal.one_ne_top,ENNReal.toReal_one] at H
  have hl := ENNReal.toReal_mono ENNReal.one_ne_top (s.low.le_one k)
  have hh := ENNReal.toReal_mono ENNReal.one_ne_top (s.high.le_one k)
  simp only [ENNReal.toReal_one] at hl hh
  have E : (s.low k).toReal-(p k).toReal=a.toReal*((s.low k).toReal-(s.high k).toReal) := by rw [H]; ring
  rw [E,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  conv_rhs => rw [← mul_one a.toReal]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  exact abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a:=s.low k)],by linarith [ENNReal.toReal_nonneg (a:=s.high k)]⟩

theorem high_cutoff {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (k : ℕ) (h : a<p k) : s.cutoff≥k := by
  by_contra! h'
  rw [s.mixture,s.low_support _ h',mul_zero,zero_add] at h
  have H : a*s.high k≤a := by simpa using mul_le_mul_right (s.high.le_one k) a
  exact not_lt_of_ge H h

end
end Janson


import Exchange
import Base
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
namespace Sakata
open Set
lemma chordGap {r γ : ℝ} {P : ℝ → ℝ} (hr : 0<r) (hg : 0<γ)
    (cv : ConvexOn ℝ (Icc 0 r) (fun s => P s - γ/2*s^2))
    (t s : ℝ) (hs : s ∈ Icc (r/3) (2*r/3)) :
    t*f s+P s+γ*r^2/72 ≤ max (t*f (r/6)+P (r/6)) (t*f (5*r/6)+P (5*r/6)) := by
  have l : r/6 < s := by linarith [hs.1]
  have u : s < 5*r/6 := by linarith [hs.2]
  have h := cv.slope_mono_adjacent (x:=r/6) (z:=5*r/6)
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ l u
  rw [div_le_div_iff₀ (sub_pos.mpr l) (sub_pos.mpr u)] at h
  have q : r^2/36 ≤ (s-r/6)*(5*r/6-s) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)]
  have k := mul_le_mul_of_nonneg_left q
    (show 0 ≤ γ/2*(5*r/6-r/6) from mul_nonneg (by positivity) (sub_nonneg.mpr (l.trans u).le))
  by_contra! hn
  obtain ⟨a,b⟩ := max_lt_iff.mp hn
  unfold f at a b
  linarith only [h,k,mul_lt_mul_of_pos_right a (sub_pos.mpr u),mul_lt_mul_of_pos_right b (sub_pos.mpr l)]

theorem robustExchange {r γ : ℝ} {P : ℝ → ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hg : 0<γ)
    (mono : StrictMonoOn P (Icc 0 r))
    (cv : ConvexOn ℝ (Icc 0 r) (fun s => P s - γ/2*s^2))
    (bd : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ P s ∧ P s ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ S T : ℝ → ℝ, Continuous S → Continuous T →
    (∀ s ∈ Icc (0:ℝ) 1, S s ≤ f s + ε) →
    (∀ s ∈ Icc (r/6) (5*r/6), f s - ε ≤ S s) →
    (∀ s ∈ Icc (0:ℝ) 1, |T s - P s| ≤ ε) →
    ∃ t ∈ Ioo 0 (16/r), ∃ a ∈ Icc 0 (r/3), ∃ b ∈ Icc (2*r/3) 1, a ≠ b ∧
      (∀ s ∈ Icc (0:ℝ) 1, t*S s+T s ≤ t*S a+T a) ∧
      (∀ s ∈ Icc (0:ℝ) 1, t*S s+T s ≤ t*S b+T b) := by
  obtain ⟨h0,h1⟩ := hr
  let Λ := 16/r
  have hp : 0 < Λ := by unfold Λ; positivity
  have lm : Λ*r = 16 := div_mul_cancel₀ _ h0.ne'
  have inc : P (r/3) < P r := mono ⟨by linarith,by linarith⟩ ⟨h0.le,le_rfl⟩ (by linarith)
  let δ := min (γ*r^2/72) (min (P r-P (r/3)) 1)
  have dp : 0 < δ := lt_min (by positivity) (lt_min (sub_pos.mpr inc) one_pos)
  let ε := δ/(4*(Λ+1))
  have ep : 0 < ε := by unfold ε; positivity
  have de : ε*(4*(Λ+1)) = δ := div_mul_cancel₀ _ (by positivity)
  have small : 2*(Λ+1)*ε < δ := by linarith
  have e1 : δ ≤ γ*r^2/72 := min_le_left _ _
  have e2 : δ ≤ P r-P (r/3) := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,ep,?_⟩
  intro S T cS cT up lo ht
  have top (t : ℝ) (ht' : t ∈ Icc 0 Λ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      t*S s+T s ≤ t*f s+P s+(Λ+1)*ε := by
    linarith [mul_le_mul_of_nonneg_left (up s hs) ht'.1,
      mul_le_mul_of_nonneg_right ht'.2 ep.le,(abs_le.mp (ht s hs)).2]
  have bot (t : ℝ) (ht' : t ∈ Icc 0 Λ) (s : ℝ) (hs : s ∈ Icc (r/6) (5*r/6)) :
      t*f s+P s-(Λ+1)*ε ≤ t*S s+T s := by
    have h : s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    linarith [mul_le_mul_of_nonneg_left (lo s hs) ht'.1,
      mul_le_mul_of_nonneg_right ht'.2 ep.le,(abs_le.mp (ht s h)).1]
  apply exchange h0 h1 hp cS cT
  · intro t h s hs
    have a := top t h s ⟨by linarith [hs.1],by linarith [hs.2]⟩
    rcases le_max_iff.mp (chordGap h0 hg cv t s hs) with b|b
    · exact lt_max_of_lt_left (by linarith [bot t h (r/6) ⟨le_rfl,by linarith⟩])
    · exact lt_max_of_lt_right (by linarith [bot t h (5*r/6) ⟨by linarith,le_rfl⟩])
  · intro s hs
    have u := mono.monotoneOn (show s ∈ Icc 0 r from ⟨hs.1, by linarith [hs.2]⟩)
      (show r/3 ∈ Icc 0 r from ⟨by linarith,by linarith⟩) hs.2
    linarith [mul_pos hp ep,(abs_le.mp (ht s ⟨hs.1,by linarith [hs.2]⟩)).2,
      (abs_le.mp (ht r ⟨h0.le,h1.le⟩)).1]
  · intro s hs
    have a := top Λ ⟨hp.le,le_rfl⟩ s ⟨by linarith [hs.1],hs.2⟩
    have b := bot Λ ⟨hp.le,le_rfl⟩ (r/6) ⟨le_rfl,by linarith⟩
    unfold f at a b
    linarith [mul_le_mul_of_nonneg_left hs.1 hp.le,
      (bd s ⟨by linarith [hs.1],hs.2⟩).2,(bd (r/6) ⟨by linarith,by linarith⟩).1]
end Sakata

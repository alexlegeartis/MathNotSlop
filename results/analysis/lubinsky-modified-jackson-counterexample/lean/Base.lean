import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic
open scoped BigOperators
open Filter Set
namespace Jackson
noncomputable section

def G (x : ℝ) : ℝ := Real.exp (-x^2)
def S : ℝ → ℝ := Real.smoothTransition
def first (b : ℝ) (x : ℝ) : ℝ := 1-S (x^2-b)
def bump (a : ℝ) (x : ℝ) : ℝ := S (x^2-a)*(1-S (x^2-(a+2)))
def band (a : ℝ) (x : ℝ) : ℝ := S (x^2-(a-1))*(1-S (x^2-(a+1)))

def B (j : ℕ) : ℝ := 10*((j:ℝ)+2)^2
def A (j : ℕ) (i : Fin (j+1)) : ℝ := B j+4+5*(i.val:ℝ)
def D (j : ℕ) : ℝ := B j+5*(j:ℝ)+8

def χ₀ (j : ℕ) := first (B j)
def χ (j : ℕ) (i : Fin (j+1)) := bump (A j i)
def bands (j : ℕ) (x : ℝ) : ℝ :=
  (1-band (B j) x)*∏ i : Fin (j+1), (1-band (A j i) x)*(1-band (A j i+2) x)
def mask (j : ℕ) (x : ℝ) : ℝ := 1-bands j x
def factor (j : ℕ) (e x : ℝ) : ℝ := (1-mask j x)+e*mask j x

theorem G_pos (x : ℝ) : 0 < G x := Real.exp_pos _
theorem G_smooth : ContDiff ℝ (⊤ : ℕ∞) G := by
  unfold G
  exact (contDiff_id.pow 2).neg.exp
theorem G_even (x : ℝ) : G (-x)=G x := by unfold G; ring_nf

theorem S_smooth : ContDiff ℝ (⊤ : ℕ∞) S := Real.smoothTransition.contDiff
theorem S_nonneg (x : ℝ) : 0 ≤ S x := Real.smoothTransition.nonneg x
theorem S_le (x : ℝ) : S x ≤ 1 := Real.smoothTransition.le_one x
theorem S_zero {x : ℝ} (h : x≤0) : S x=0 := Real.smoothTransition.zero_of_nonpos h
theorem S_one {x : ℝ} (h : 1≤x) : S x=1 := Real.smoothTransition.one_of_one_le h

theorem first_smooth (b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (first b) := by
  unfold first
  exact contDiff_const.sub (S_smooth.comp ((contDiff_id.pow 2).sub contDiff_const))
theorem bump_smooth (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bump a) := by
  unfold bump
  exact (S_smooth.comp ((contDiff_id.pow 2).sub contDiff_const)).mul
    (contDiff_const.sub (S_smooth.comp ((contDiff_id.pow 2).sub contDiff_const)))
theorem band_smooth (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (band a) := by
  unfold band
  exact (S_smooth.comp ((contDiff_id.pow 2).sub contDiff_const)).mul
    (contDiff_const.sub (S_smooth.comp ((contDiff_id.pow 2).sub contDiff_const)))

theorem first_bounds (b x : ℝ) : 0≤first b x ∧ first b x≤1 := by
  unfold first
  constructor <;> linarith [S_le (x^2-b), S_nonneg (x^2-b)]
theorem bump_bounds (a x : ℝ) : 0≤bump a x ∧ bump a x≤1 := by
  unfold bump
  have ha := S_nonneg (x^2-a)
  have hb : 0≤1-S (x^2-(a+2)) := sub_nonneg.mpr (S_le _)
  have hc : 1-S (x^2-(a+2))≤1 := by linarith [S_nonneg (x^2-(a+2))]
  exact ⟨mul_nonneg ha hb, mul_le_one₀ (S_le _) hb hc⟩
theorem band_bounds (a x : ℝ) : 0≤band a x ∧ band a x≤1 := by
  unfold band
  have ha := S_nonneg (x^2-(a-1))
  have hb : 0≤1-S (x^2-(a+1)) := sub_nonneg.mpr (S_le _)
  have hc : 1-S (x^2-(a+1))≤1 := by linarith [S_nonneg (x^2-(a+1))]
  exact ⟨mul_nonneg ha hb, mul_le_one₀ (S_le _) hb hc⟩

theorem first_one {b x : ℝ} (h : x^2≤b) : first b x=1 := by
  simp [first,S_zero (by linarith : x^2-b≤0)]
theorem first_zero {b x : ℝ} (h : b+1≤x^2) : first b x=0 := by
  simp [first,S_one (by linarith : 1≤x^2-b)]
theorem bump_zero_left {a x : ℝ} (h : x^2≤a) : bump a x=0 := by
  simp [bump,S_zero (by linarith : x^2-a≤0)]
theorem bump_zero_right {a x : ℝ} (h : a+3≤x^2) : bump a x=0 := by
  simp [bump,S_one (by linarith : 1≤x^2-(a+2))]
theorem bump_one {a x : ℝ} (h₁ : a+1≤x^2) (h₂ : x^2≤a+2) : bump a x=1 := by
  simp [bump,S_one (by linarith : 1≤x^2-a),S_zero (by linarith : x^2-(a+2)≤0)]
theorem band_zero_left {a x : ℝ} (h : x^2≤a-1) : band a x=0 := by
  simp [band,S_zero (by linarith : x^2-(a-1)≤0)]
theorem band_zero_right {a x : ℝ} (h : a+2≤x^2) : band a x=0 := by
  simp [band,S_one (by linarith : 1≤x^2-(a+1))]
theorem band_one {a x : ℝ} (h₁ : a≤x^2) (h₂ : x^2≤a+1) : band a x=1 := by
  simp [band,S_one (by linarith : 1≤x^2-(a-1)),S_zero (by linarith : x^2-(a+1)≤0)]

theorem band_lt_one {a x : ℝ} (h : x^2<a ∨ a+1<x^2) : band a x<1 := by
  rcases h with h | h
  · have h₁ := Real.smoothTransition.lt_one_of_lt_one (show x^2-(a-1)<1 by linarith)
    have h₂ : 0≤S (x^2-(a-1)) := S_nonneg _
    have h₃ : 1-S (x^2-(a+1))≤1 := by linarith [S_nonneg (x^2-(a+1))]
    unfold band S at *
    nlinarith [mul_le_mul_of_nonneg_left h₃ h₂]
  · have h₁ : 0<S (x^2-(a+1)) := Real.smoothTransition.pos_of_pos (by linarith)
    have h₂ : 0≤1-S (x^2-(a+1)) := sub_nonneg.mpr (S_le _)
    have h₃ := S_le (x^2-(a-1))
    unfold band
    nlinarith [mul_le_mul_of_nonneg_right h₃ h₂]

theorem B_pos (j : ℕ) : 1<B j := by
  unfold B
  have h : 0≤(j:ℝ) := Nat.cast_nonneg _
  nlinarith
theorem A_ge (j : ℕ) (i : Fin (j+1)) : B j+4≤A j i := by
  unfold A
  have h : 0≤(i.val:ℝ) := Nat.cast_nonneg _
  linarith
theorem A_le (j : ℕ) (i : Fin (j+1)) : A j i+4≤D j := by
  have hi : (i.val:ℝ)≤j := by exact_mod_cast (show i.val≤j by omega)
  unfold A D
  linarith
theorem D_step (j : ℕ) : D j+1<B (j+1) := by
  unfold D B
  push_cast
  have h : 0≤(j:ℝ) := Nat.cast_nonneg _
  nlinarith
theorem B_mono : Monotone B := by
  intro j k hjk
  unfold B
  have h : (j:ℝ)≤k := by exact_mod_cast hjk
  have hj : 0≤(j:ℝ) := Nat.cast_nonneg _
  have hk : 0≤(k:ℝ) := Nat.cast_nonneg _
  nlinarith
theorem separated {j : ℕ} (i k : Fin (j+1)) (h : i<k) : A j i+4<A j k := by
  have hh : i.val+1≤k.val := by omega
  have hr : (i.val:ℝ)+1≤k.val := by exact_mod_cast hh
  unfold A
  linarith

theorem bands_bounds (j : ℕ) (x : ℝ) : 0≤bands j x ∧ bands j x≤1 := by
  have hnon (a : ℝ) : 0≤1-band a x := sub_nonneg.mpr (band_bounds a x).2
  have hle (a : ℝ) : 1-band a x≤1 := by linarith [(band_bounds a x).1]
  have hpn (i : Fin (j+1)) : 0≤(1-band (A j i) x)*(1-band (A j i+2) x) :=
    mul_nonneg (hnon _) (hnon _)
  have hpl (i : Fin (j+1)) : (1-band (A j i) x)*(1-band (A j i+2) x)≤1 :=
    mul_le_one₀ (hle _) (hnon _) (hle _)
  unfold bands
  exact ⟨mul_nonneg (hnon _) (Finset.prod_nonneg fun i _ => hpn i),
    mul_le_one₀ (hle _) (Finset.prod_nonneg fun i _ => hpn i) (Finset.prod_le_one (fun i _ => hpn i) (fun i _ => hpl i))⟩

theorem mask_bounds (j : ℕ) (x : ℝ) : 0≤mask j x ∧ mask j x≤1 := by
  unfold mask
  constructor <;> linarith [(bands_bounds j x).1,(bands_bounds j x).2]

theorem factor_bounds (j : ℕ) (e x : ℝ) (_he : 0≤e) (he' : e≤1) :
    e≤factor j e x ∧ factor j e x≤1 := by
  unfold factor
  have h := mask_bounds j x
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr h.2),
    mul_nonneg (sub_nonneg.mpr he') h.1]

theorem bands_left {j : ℕ} {x : ℝ} (h : x^2≤B j-1) : bands j x=1 := by
  have hf (i : Fin (j+1)) : band (A j i) x=0 :=
    band_zero_left (by linarith [A_ge j i])
  have hg (i : Fin (j+1)) : band (A j i+2) x=0 :=
    band_zero_left (by linarith [A_ge j i])
  simp [bands,band_zero_left h,hf,hg]
theorem bands_right {j : ℕ} {x : ℝ} (h : D j≤x^2) : bands j x=1 := by
  have hh : B j+2≤x^2 := by
    unfold D at h
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hf (i : Fin (j+1)) : band (A j i) x=0 :=
    band_zero_right (by linarith [A_le j i])
  have hg (i : Fin (j+1)) : band (A j i+2) x=0 :=
    band_zero_right (by linarith [A_le j i])
  simp [bands,band_zero_right hh,hf,hg]
theorem factor_left {j : ℕ} {e x : ℝ} (h : x^2≤B j-1) : factor j e x=1 := by
  simp [factor,mask,bands_left h]
theorem factor_right {j : ℕ} {e x : ℝ} (h : D j≤x^2) : factor j e x=1 := by
  simp [factor,mask,bands_right h]

theorem mask_head {j : ℕ} {x : ℝ} (h₁ : B j≤x^2) (h₂ : x^2≤B j+1) :
    mask j x=1 := by simp [mask,bands,band_one h₁ h₂]
theorem mask_tail_left {j : ℕ} {x : ℝ} (i : Fin (j+1))
    (h₁ : A j i≤x^2) (h₂ : x^2≤A j i+1) : mask j x=1 := by
  have hzero : (∏ k : Fin (j+1), (1-band (A j k) x)*(1-band (A j k+2) x))=0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [band_one h₁ h₂]
  simp [mask,bands,hzero]
theorem mask_tail_right {j : ℕ} {x : ℝ} (i : Fin (j+1))
    (h₁ : A j i+2≤x^2) (h₂ : x^2≤A j i+3) : mask j x=1 := by
  have hzero : (∏ k : Fin (j+1), (1-band (A j k) x)*(1-band (A j k+2) x))=0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [band_one h₁ (by linarith : x^2≤A j i+2+1)]
  simp [mask,bands,hzero]

theorem factor_plateau_pos {j : ℕ} {x : ℝ} (i : Fin (j+1))
    (h₁ : A j i+1<x^2) (h₂ : x^2<A j i+2) : 0<factor j 0 x := by
  have hf : 0<1-band (B j) x := sub_pos.mpr (band_lt_one (Or.inr (by linarith [A_ge j i])))
  have ht (k : Fin (j+1)) :
      0<(1-band (A j k) x)*(1-band (A j k+2) x) := by
    rcases lt_trichotomy k i with h | rfl | h
    · have hsep := separated k i h
      exact mul_pos (sub_pos.mpr (band_lt_one (Or.inr (by linarith))))
        (sub_pos.mpr (band_lt_one (Or.inr (by linarith))))
    · exact mul_pos (sub_pos.mpr (band_lt_one (Or.inr (by linarith))))
        (sub_pos.mpr (band_lt_one (Or.inl (by linarith))))
    · have hsep := separated i k h
      exact mul_pos (sub_pos.mpr (band_lt_one (Or.inl (by linarith))))
        (sub_pos.mpr (band_lt_one (Or.inl (by linarith))))
  simp only [factor,mask,zero_mul,add_zero,sub_sub_cancel]
  exact mul_pos hf (Finset.prod_pos fun k _ => ht k)

theorem factor_smooth (j : ℕ) (e : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (factor j e) := by
  have hb : ContDiff ℝ (⊤ : ℕ∞) (bands j) := by
    unfold bands
    apply (contDiff_const.sub (band_smooth _)).mul
    exact contDiff_prod (fun i _ => (contDiff_const.sub (band_smooth _)).mul
      (contDiff_const.sub (band_smooth _)))
  have hm : ContDiff ℝ (⊤ : ℕ∞) (mask j) := contDiff_const.sub hb
  unfold factor
  exact (contDiff_const.sub hm).add (contDiff_const.mul hm)

theorem factor_even (j : ℕ) (e x : ℝ) : factor j e (-x)=factor j e x := by
  simp [factor,mask,bands,band]
theorem χ₀_even (j : ℕ) (x : ℝ) : χ₀ j (-x)=χ₀ j x := by simp [χ₀,first]
theorem χ_even (j : ℕ) (i : Fin (j+1)) (x : ℝ) : χ j i (-x)=χ j i x := by simp [χ,bump]
end
end Jackson

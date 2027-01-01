import CompactMain
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Lp.ProdLp
open Set Filter Topology
open scoped ContDiff
namespace BG
noncomputable section

/-- Scalar specialization of Azagra's smooth maximum. The fixed constants
    come from taking the smooth max of t and 103/100 with width 2/100. -/
structure MaxData where
  phi : ℝ→ℝ
  smooth : ContDiff ℝ ∞ phi
  convex : ConvexOn ℝ univ phi
  lower : ∀ t, max t (103/100)≤phi t
  upper : ∀ t, phi t≤max t (103/100)+1/100
  left : ∀ t, t≤101/100 → phi t=103/100
  right : ∀ t, 105/100≤t → phi t=t
  mono : Monotone phi
  lip : ∀ x y, x≤y → phi y-phi x≤y-x

def SmoothMaxInput : Prop := Nonempty MaxData

def mix (D : MaxData) (a b : ℝ) : ℝ := if b=0 then a else b*D.phi (a/b)

lemma mix_ge (D : MaxData) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    a≤mix D a b ∧ (103/100)*b≤mix D a b := by
  rcases hb.eq_or_lt with rfl|hb'
  · simp [mix,ha]
  rw [mix,if_neg hb'.ne']
  have hh := D.lower (a/b)
  have h1 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hh) hb'.le
  have h2 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hh) hb'.le
  rw [mul_comm b (a/b),div_mul_cancel₀ _ hb'.ne'] at h1
  exact ⟨h1, by linarith⟩
lemma mix_nonneg (D : MaxData) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    0≤mix D a b := ha.trans (mix_ge D ha hb).1
lemma mix_left (D : MaxData) {a b : ℝ} (hb : 0≤b) (h : (105/100)*b≤a) :
    mix D a b=a := by
  rcases hb.eq_or_lt with rfl|hb'
  · simp [mix]
  rw [mix,if_neg hb'.ne',D.right _ ((le_div_iff₀ hb').2 h),mul_comm,div_mul_cancel₀ _ hb'.ne']
lemma mix_right (D : MaxData) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (h : a≤(101/100)*b) :
    mix D a b=(103/100)*b := by
  rcases hb.eq_or_lt with rfl|hb'
  · have : a=0 := by linarith
    simp [mix,this]
  rw [mix,if_neg hb'.ne',D.left _ ((div_le_iff₀ hb').2 h)]
  ring
lemma mix_upper (D : MaxData) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    mix D a b≤a+(104/100)*b := by
  rcases hb.eq_or_lt with rfl|hb'
  · simp [mix]
  rw [mix,if_neg hb'.ne']
  have hh := D.upper (a/b)
  rcases le_total (a/b) (103/100) with h|h
  · rw [max_eq_right h] at hh
    nlinarith [mul_le_mul_of_nonneg_left hh hb'.le]
  · rw [max_eq_left h] at hh
    have hh' := mul_le_mul_of_nonneg_left hh hb'.le
    rw [mul_add,mul_comm b (a/b),div_mul_cancel₀ _ hb'.ne'] at hh'
    nlinarith
lemma mix_hom (D : MaxData) {a b t : ℝ} (ht : 0≤t) :
    mix D (t*a) (t*b)=t*mix D a b := by
  rcases ht.eq_or_lt with rfl|ht'
  · simp [mix]
  by_cases hb : b=0
  · simp [mix,hb]
  rw [mix,if_neg (mul_ne_zero ht'.ne' hb),mix,if_neg hb]
  rw [show t*a/(t*b)=a/b by field_simp]
  ring
lemma mix_mono_a (D : MaxData) {a₁ a₂ b : ℝ} (ha : a₁≤a₂) (hb : 0≤b) :
    mix D a₁ b≤mix D a₂ b := by
  rcases hb.eq_or_lt with rfl|hb'
  · simpa [mix] using ha
  simp only [mix,if_neg hb'.ne']
  exact mul_le_mul_of_nonneg_left (D.mono (div_le_div_of_nonneg_right ha hb'.le)) hb'.le
lemma mix_lip_a (D : MaxData) {a₁ a₂ b : ℝ} (ha : a₁≤a₂) (hb : 0≤b) :
    mix D a₂ b-mix D a₁ b≤a₂-a₁ := by
  rcases hb.eq_or_lt with rfl|hb'
  · simp [mix]
  have h := mul_le_mul_of_nonneg_left (D.lip _ _ (div_le_div_of_nonneg_right ha hb'.le)) hb'.le
  rw [mul_sub,mul_sub,mul_comm b (a₂/b),mul_comm b (a₁/b),div_mul_cancel₀ _ hb'.ne',div_mul_cancel₀ _ hb'.ne'] at h
  simpa [mix,hb'.ne'] using h
lemma mix_mono_b (D : MaxData) {a b₁ b₂ : ℝ} (ha : 0≤a) (h1 : 0≤b₁) (hb : b₁≤b₂) :
    mix D a b₁≤mix D a b₂ := by
  rcases h1.eq_or_lt with rfl|h1'
  · simpa [mix] using (mix_ge D ha hb).1
  have h2 : 0<b₂ := h1'.trans_le hb
  have h := div_le_div_of_nonneg_left ha h1' hb
  have hl := D.lip (a/b₂) (a/b₁) h
  have hl' := mul_le_mul_of_nonneg_left hl h1'.le
  have hlow := (le_max_left (a/b₂) (103/100:ℝ)).trans (D.lower _)
  have hh := mul_le_mul_of_nonneg_left hlow (show 0≤b₂-b₁ by linarith)
  have he : b₁*(a/b₁-a/b₂)=(b₂-b₁)*(a/b₂) := by field_simp
  rw [he,mul_sub] at hl'
  simp only [mix,if_neg h1'.ne',if_neg h2.ne']
  nlinarith
lemma mix_mono (D : MaxData) {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁≤a₂) (hb : b₁≤b₂)
    (ha₁ : 0≤a₁) (hb₁ : 0≤b₁) :
    mix D a₁ b₁≤mix D a₂ b₂ :=
  (mix_mono_a D ha hb₁).trans (mix_mono_b D (ha₁.trans ha) hb₁ hb)

lemma mix_add (D : MaxData) {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0≤a₁) (ha₂ : 0≤a₂)
    (hb₁ : 0≤b₁) (hb₂ : 0≤b₂) :
    mix D (a₁+a₂) (b₁+b₂)≤mix D a₁ b₁+mix D a₂ b₂ := by
  rcases hb₁.eq_or_lt with rfl|h1
  · rw [zero_add]
    have h := mix_lip_a D (show a₂≤a₁+a₂ by linarith) hb₂
    have hz : mix D a₁ 0=a₁ := by simp [mix]
    rw [hz]
    linarith
  rcases hb₂.eq_or_lt with rfl|h2
  · rw [add_zero]
    have h := mix_lip_a D (show a₁≤a₁+a₂ by linarith) hb₁
    have hz : mix D a₂ 0=a₂ := by simp [mix]
    rw [hz]
    linarith
  have hs : 0<b₁+b₂ := by positivity
  have H := D.convex.2 (show a₁/b₁∈univ by simp) (show a₂/b₂∈univ by simp)
    (show 0≤b₁/(b₁+b₂) by positivity) (show 0≤b₂/(b₁+b₂) by positivity)
    (show b₁/(b₁+b₂)+b₂/(b₁+b₂)=1 by field_simp)
  simp only [smul_eq_mul] at H
  have he : b₁/(b₁+b₂)*(a₁/b₁)+b₂/(b₁+b₂)*(a₂/b₂)=(a₁+a₂)/(b₁+b₂) := by field_simp
  rw [he] at H
  have HH := mul_le_mul_of_nonneg_left H hs.le
  simp only [mix,if_neg h1.ne',if_neg h2.ne',if_neg hs.ne']
  have hE : (b₁+b₂)*(b₁/(b₁+b₂)*D.phi (a₁/b₁)+b₂/(b₁+b₂)*D.phi (a₂/b₂)) = b₁*D.phi (a₁/b₁)+b₂*D.phi (a₂/b₂) := by field_simp
  rwa [hE] at HH

def eu2 (a b : ℝ) : ℝ := Real.sqrt (a^2+b^2)
lemma eu2_nonneg (a b : ℝ) : 0≤eu2 a b := Real.sqrt_nonneg _
lemma eu2_sq (a b : ℝ) : (eu2 a b)^2=a^2+b^2 := by unfold eu2; rw [Real.sq_sqrt (by positivity)]
lemma eu2_ge_left {a b : ℝ} (ha : 0≤a) : a≤eu2 a b := by
  have hs := eu2_sq a b
  have hn := eu2_nonneg a b
  by_contra hn'
  have hlt : eu2 a b<a := lt_of_not_ge hn'
  nlinarith
lemma eu2_mono {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁≤a₂) (hb : b₁≤b₂) (h0 : 0≤a₁) (h1 : 0≤b₁) :
    eu2 a₁ b₁≤eu2 a₂ b₂ := by
  unfold eu2; apply Real.sqrt_le_sqrt
  nlinarith [pow_le_pow_left₀ h0 ha 2,pow_le_pow_left₀ h1 hb 2]
lemma eu2_hom (a b t : ℝ) (ht : 0≤t) : eu2 (t*a) (t*b)=t*eu2 a b := by
  apply (sq_eq_sq₀ (eu2_nonneg _ _) (mul_nonneg ht (eu2_nonneg _ _))).1
  rw [eu2_sq,show (t*eu2 a b)^2=t^2*(eu2 a b)^2 by ring,eu2_sq]; ring
lemma eu2_eq_norm (a b : ℝ) : eu2 a b=‖WithLp.toLp 2 (a,b)‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [eu2,Real.norm_eq_abs,sq_abs]
lemma eu2_add (a b c d : ℝ) : eu2 (a+c) (b+d)≤ eu2 a b+eu2 c d := by
  rw [eu2_eq_norm,eu2_eq_norm,eu2_eq_norm]
  change ‖WithLp.toLp 2 ((a,b)+(c,d))‖ ≤ _
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

def outer (D : MaxData) (a b : ℝ) := eu2 |a| (mix D |a| |b|)
lemma outer_abs (D : MaxData) (a b : ℝ) : outer D |a| |b|=outer D a b := by simp [outer]
lemma outer_mono (D : MaxData) {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁≤a₂) (hb : b₁≤b₂)
    (ha₁ : 0≤a₁) (hb₁ : 0≤b₁) :
    outer D a₁ b₁≤outer D a₂ b₂ := by
  simp only [outer,abs_of_nonneg ha₁,abs_of_nonneg hb₁,abs_of_nonneg (ha₁.trans ha),abs_of_nonneg (hb₁.trans hb)]
  exact eu2_mono ha (mix_mono D ha hb ha₁ hb₁) ha₁ (mix_nonneg D ha₁ hb₁)
lemma outer_ge_left (D : MaxData) (a b : ℝ) : |a|≤outer D a b := eu2_ge_left (abs_nonneg _)
lemma outer_nonneg (D : MaxData) (a b : ℝ) : 0≤outer D a b := eu2_nonneg _ _
lemma outer_zero (D : MaxData) : outer D 0 0=0 := by simp [outer,mix,eu2]
lemma outer_hom (D : MaxData) (t a b : ℝ) :
    outer D (t*a) (t*b) = |t| * outer D a b := by
  rw [outer,abs_mul,abs_mul,mix_hom D (abs_nonneg _),eu2_hom _ _ _ (abs_nonneg _)]
  rfl
lemma outer_add (D : MaxData) (a b c d : ℝ) :
    outer D (a+c) (b+d)≤outer D a b+outer D c d := by
  have h1 := outer_mono D (abs_add_le a c) (abs_add_le b d) (abs_nonneg _) (abs_nonneg _)
  rw [outer_abs] at h1
  have h2 := mix_add D (abs_nonneg a) (abs_nonneg c) (abs_nonneg b) (abs_nonneg d)
  have h3 := eu2_mono (le_refl (|a|+|c|)) h2 (by positivity)
    (mix_nonneg D (by positivity) (by positivity))
  have h4 := eu2_add |a| (mix D |a| |b|) |c| (mix D |c| |d|)
  have hh : outer D (|a|+|c|) (|b|+|d|)=eu2 (|a|+|c|) (mix D (|a|+|c|) (|b|+|d|)) := by
    unfold outer; rw [abs_of_nonneg (by positivity : 0≤|a|+|c|),abs_of_nonneg (by positivity : 0≤|b|+|d|)]
  rw [hh] at h1
  exact h1.trans (h3.trans h4)

end
end BG

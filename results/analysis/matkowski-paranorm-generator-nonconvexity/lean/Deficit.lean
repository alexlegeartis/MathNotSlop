import Generator
noncomputable section
namespace Matk
open Set Filter

def phys (g : ℝ→ℝ) (a b : ℝ) := g (a+b)-g a-g b
def D {g : ℝ→ℝ} (hg : Good g) (s t : ℝ) := g (invG hg s+invG hg t)-s-t
def d0 := phys f0
def D0 := D f0_good
def Df := D f_good
def A (a : ℝ) := a/(1+a)
def B (a b : ℝ) := 1+1/(1+a+b)
def d : ℝ := 1-2*eps

theorem D_phys {g : ℝ→ℝ} (hg : Good g) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    D hg s t=phys g (invG hg s) (invG hg t) := by
  unfold D phys; rw [g_inv hg hs,g_inv hg ht]
theorem D_zero_left {g : ℝ→ℝ} (hg : Good g) {t : ℝ} (ht : 0 ≤ t) : D hg 0 t=0 := by
  unfold D; rw [inv_zero hg,zero_add,g_inv hg ht]; ring
theorem D_zero_right {g : ℝ→ℝ} (hg : Good g) {s : ℝ} (hs : 0 ≤ s) : D hg s 0=0 := by
  unfold D; rw [inv_zero hg,add_zero,g_inv hg hs]; ring

theorem d0_formula {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : d0 a b=A a*A b*B a b := by
  unfold d0 phys f0 A B
  have ha' : 1+a≠0 := by positivity
  have hb' : 1+b≠0 := by positivity
  have hab : 1+(a+b)≠0 := by positivity
  have hab' : 1+a+b≠0 := by positivity
  field_simp [ha',hb',hab,hab']
  <;> ring
theorem A_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ A a := by unfold A; positivity
theorem A_pos {a : ℝ} (ha : 0<a) : 0<A a := by unfold A; positivity
theorem B_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0<B a b := by unfold B; positivity
theorem B_ge_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ B a b := by unfold B; exact le_add_of_nonneg_right (by positivity)
theorem d0_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ d0 a b := by
  rw [d0_formula ha hb]; exact mul_nonneg (mul_nonneg (A_nonneg ha) (A_nonneg hb)) (B_pos ha hb).le
theorem d0_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) : 0<d0 a b := by
  rw [d0_formula ha.le hb.le]; exact mul_pos (mul_pos (A_pos ha) (A_pos hb)) (B_pos ha.le hb.le)
theorem D0_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ D0 s t := by
  unfold D0; rw [D_phys f0_good hs ht]; exact d0_nonneg (inv_nonneg _ _) (inv_nonneg _ _)
theorem D0_pos {s t : ℝ} (hs : 0<s) (ht : 0<t) : 0<D0 s t := by
  unfold D0; rw [D_phys f0_good hs.le ht.le]; exact d0_pos (inv_pos _ hs) (inv_pos _ ht)

theorem A_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : A a ≤ A b := by
  have hb:=ha.trans hab
  unfold A
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith
theorem A_third {a : ℝ} (ha : 1/2 ≤ a) : 1/3 ≤ A a := by
  unfold A
  apply (le_div_iff₀ (by positivity)).2
  linarith
theorem A_min_half {a : ℝ} (ha : 0 ≤ a) : min a 1/2 ≤ A a := by
  unfold A
  by_cases h : a ≤ 1
  · rw [min_eq_left h]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_nonneg ha (by linarith : 0 ≤ 1-a)]
  · rw [min_eq_right (le_of_not_ge h)]
    apply (le_div_iff₀ (by positivity)).2
    linarith

theorem d0_large_left {a b : ℝ} (ha : 1/2 ≤ a) (hb : 0 ≤ b) :
    (1/6:ℝ)*min (min a b) 1 ≤ d0 a b := by
  have ha0:0 ≤ a:=by linarith
  have hm : 0 ≤ min b 1 := le_min hb (by norm_num)
  have he : min (min a b) 1 ≤ min b 1 := min_le_min_right _ (min_le_right _ _)
  rw [d0_formula ha0 hb]
  calc
    _ ≤ (1/6:ℝ)*min b 1 := mul_le_mul_of_nonneg_left he (by norm_num)
    _=(1/3:ℝ)*(min b 1/2)*1 := by ring
    _ ≤ A a*A b*B a b := mul_le_mul
      (mul_le_mul (A_third ha) (A_min_half hb) (by positivity) (A_nonneg ha0))
      (B_ge_one ha0 hb) (by norm_num) (mul_nonneg (A_nonneg ha0) (A_nonneg hb))

theorem d0_large {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1<a+b) :
    (1/6:ℝ)*min (min a b) 1 ≤ d0 a b := by
  by_cases ha' : 1/2 ≤ a
  · exact d0_large_left ha' hb
  · have hb' : 1/2 ≤ b := by linarith
    have hh:=d0_large_left hb' ha
    have he : d0 b a=d0 a b := by unfold d0 phys; rw [add_comm b a]; ring
    rwa [he,min_comm b a] at hh

-- Uniform absolute error of the tent addition difference.
theorem tent_phys_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |phys tent a b| ≤ 3*min (min a b) 1 := by
  have h1:=abs_le.mp (tent_lipschitz (a+b) b)
  have h2:=abs_le.mp (tent_lipschitz (a+b) a)
  rw [add_sub_cancel_right,abs_of_nonneg ha] at h1
  rw [add_sub_cancel_left,abs_of_nonneg hb] at h2
  have hA : |phys tent a b| ≤ 3*a := by
    apply abs_le.2
    unfold phys
    constructor <;> linarith [h1.1,h1.2,tent_nonneg a,tent_le_x ha]
  have hB : |phys tent a b| ≤ 3*b := by
    apply abs_le.2
    unfold phys
    constructor <;> linarith [h2.1,h2.2,tent_nonneg b,tent_le_x hb]
  have hC : |phys tent a b| ≤ 3 := by
    apply abs_le.2
    unfold phys
    constructor <;> linarith [tent_nonneg (a+b),tent_nonneg a,tent_nonneg b,tent_le_one (a+b),tent_le_one a,tent_le_one b]
  have hD : |phys tent a b|/3 ≤ min (min a b) 1 := le_min (le_min (by linarith) (by linarith)) (by linarith)
  linarith

theorem perturbed_physical {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1-18*eps)*d0 a b ≤ phys f a b ∧ phys f a b ≤ (1+18*eps)*d0 a b := by
  have he : phys f a b=d0 a b+eps*phys tent a b := by unfold d0 phys f; ring
  rw [he]
  have heps : 0 ≤ eps := by norm_num [eps]
  have h0:=d0_nonneg ha hb
  by_cases hs : a+b ≤ 1
  · have hh : phys tent a b=0 := by
      unfold phys
      rw [tent_below hs,tent_below (by linarith),tent_below (by linarith)]
      ring
    rw [hh]
    have h := mul_nonneg heps h0
    constructor <;> nlinarith
  · have hl:=d0_large ha hb (lt_of_not_ge hs)
    have hE:=tent_phys_bound ha hb
    have hh : |phys tent a b| ≤ 18*d0 a b := by linarith
    have h1:=mul_le_mul_of_nonneg_left (abs_le.mp hh).1 heps
    have h2:=mul_le_mul_of_nonneg_left (abs_le.mp hh).2 heps
    constructor <;> nlinarith

-- Direct rational scale comparison; no ordinary convexity premise needed.
theorem f0_scale_down {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    f0 (c*a) ≤ c*f0 a := by
  unfold f0
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hh : 0 ≤ (1-c)*c*a^2 := by positivity
  nlinarith
theorem inv_comparison {s : ℝ} (hs : 0 ≤ s) :
    d*invG f0_good s ≤ invG f_good s ∧ invG f_good s ≤ invG f0_good s := by
  let a:=invG f0_good s
  let a' := invG f_good s
  have ha : 0 ≤ a := inv_nonneg _ _
  have ha' : 0 ≤ a' := inv_nonneg _ _
  have hd : 0 ≤ d := by norm_num [d,eps]
  have hd1 : d ≤ 1 := by norm_num [d,eps]
  change d*a ≤ a' ∧ a' ≤ a
  have h0 : f0 a=s := g_inv f0_good hs
  have h1 : f a'=s := g_inv f_good hs
  have hUp := f0_le_f a'
  rw [h1,←h0] at hUp
  refine ⟨?_,(f0_good.le_iff ha' ha).1 hUp⟩
  apply (f_good.le_iff (mul_nonneg hd ha) ha').1
  rw [h1]
  calc
    f (d*a) ≤ (1+2*eps)*f0 (d*a) := f_le_scaled (mul_nonneg hd ha)
    _ ≤ (1+2*eps)*(d*f0 a) := mul_le_mul_of_nonneg_left (f0_scale_down ha hd hd1) (by norm_num [eps])
    _ ≤ s := by
      rw [h0]
      have hh : (1+2*eps)*d ≤ 1 := by norm_num [d,eps]
      nlinarith [mul_le_mul_of_nonneg_right hh hs]

theorem A_compare {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hL : d*a ≤ a') (hU : a' ≤ a) :
    d*A a ≤ A a' ∧ A a' ≤ A a := by
  refine ⟨?_,A_mono ha' hU⟩
  unfold A
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ ≤ a'*(1+a') := mul_le_mul_of_nonneg_right hL (by positivity)
    _ ≤ a'*(1+a) := mul_le_mul_of_nonneg_left (by linarith) ha'

theorem B_compare {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (hLa : d*a ≤ a') (hLb : d*b ≤ b') (hUa : a' ≤ a) (hUb : b' ≤ b) :
    B a b ≤ B a' b' ∧ d*B a' b' ≤ B a b := by
  unfold B
  have hd : 0 ≤ d := by norm_num [d,eps]
  have hd1 : d ≤ 1 := by norm_num [d,eps]
  have h1 : 1+a'+b' ≤ 1+a+b := by linarith
  have hh := one_div_le_one_div_of_le (by positivity : 0<1+a'+b') h1
  refine ⟨by linarith,?_⟩
  have h2 : d*(1+a+b) ≤ 1+a'+b' := by nlinarith
  have h3 : d/(1+a'+b') ≤ 1/(1+a+b) := (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa using h2)
  rw [←mul_one_div] at h3
  nlinarith

theorem d0_compare {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (hLa : d*a ≤ a') (hLb : d*b ≤ b') (hUa : a' ≤ a) (hUb : b' ≤ b) :
    d^2*d0 a b ≤ d0 a' b' ∧ d0 a' b' ≤ d0 a b/d := by
  rw [d0_formula ha hb,d0_formula ha' hb']
  have hd : 0<d := by norm_num [d,eps]
  have hA:=A_compare ha ha' hLa hUa
  have hB:=A_compare hb hb' hLb hUb
  have hC:=B_compare ha hb ha' hb' hLa hLb hUa hUb
  constructor
  · calc
      _=(d*A a)*(d*A b)*B a b := by ring
      _ ≤ A a'*A b'*B a' b' := mul_le_mul
        (mul_le_mul hA.1 hB.1 (mul_nonneg hd.le (A_nonneg hb)) (A_nonneg ha'))
        hC.1 (B_pos ha hb).le (mul_nonneg (A_nonneg ha') (A_nonneg hb'))
  · apply (le_div_iff₀ hd).2
    calc
      _=A a'*A b'*(d*B a' b') := by ring
      _ ≤ A a*A b*B a b := mul_le_mul
        (mul_le_mul hA.2 hB.2 (A_nonneg hb') (A_nonneg ha))
        hC.2 (mul_nonneg hd.le (B_pos ha' hb').le) (mul_nonneg (A_nonneg ha) (A_nonneg hb))

theorem transformed_comparison {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (99/100:ℝ)*D0 s t ≤ Df s t ∧ Df s t ≤ (101/100:ℝ)*D0 s t := by
  unfold D0 Df
  rw [D_phys f0_good hs ht,D_phys f_good hs ht]
  let a:=invG f0_good s
  let b:=invG f0_good t
  let a':=invG f_good s
  let b':=invG f_good t
  have ha : 0 ≤ a:=inv_nonneg _ _
  have hb : 0 ≤ b:=inv_nonneg _ _
  have ha':0 ≤ a':=inv_nonneg _ _
  have hb':0 ≤ b':=inv_nonneg _ _
  have hA:=inv_comparison hs
  have hB:=inv_comparison ht
  have hc:=d0_compare ha hb ha' hb' hA.1 hB.1 hA.2 hB.2
  have hp:=perturbed_physical ha' hb'
  have hn:=d0_nonneg ha hb
  change (99/100:ℝ)*d0 a b ≤ phys f a' b' ∧ phys f a' b' ≤ (101/100:ℝ)*d0 a b
  constructor
  · calc
      _ ≤ ((1-18*eps)*d^2)*d0 a b := mul_le_mul_of_nonneg_right (by norm_num [eps,d]) hn
      _=(1-18*eps)*(d^2*d0 a b) := by ring
      _ ≤ (1-18*eps)*d0 a' b' := mul_le_mul_of_nonneg_left hc.1 (by norm_num [eps])
      _ ≤ _ := hp.1
  · calc
      _ ≤ (1+18*eps)*d0 a' b' := hp.2
      _ ≤ (1+18*eps)*(d0 a b/d) := mul_le_mul_of_nonneg_left hc.2 (by norm_num [eps])
      _=((1+18*eps)/d)*d0 a b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [eps,d]) hn

theorem small_unchanged {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s ≤ 1/6) (ht' : t ≤ 1/6) :
    Df s t=D0 s t := by
  let a:=invG f0_good s
  let b:=invG f0_good t
  have ha : 0 ≤ a := inv_nonneg _ _
  have hb : 0 ≤ b := inv_nonneg _ _
  have h1 : invG f0_good (1/6)=1/2 := by
    have hh:=inv_g f0_good (show (0:ℝ) ≤ 1/2 by norm_num)
    norm_num [f0] at hh
    exact hh
  have ha1 : a ≤ 1/2 := by have hh:=inv_le f0_good hs (by norm_num : (0:ℝ) ≤ 1/6) hs'; rw [h1] at hh; exact hh
  have hb1 : b ≤ 1/2 := by have hh:=inv_le f0_good ht (by norm_num : (0:ℝ) ≤ 1/6) ht'; rw [h1] at hh; exact hh
  have hA : f a=s := by rw [f_eq_below (by linarith)]; exact g_inv _ hs
  have hB : f b=t := by rw [f_eq_below (by linarith)]; exact g_inv _ ht
  have hqA : invG f_good s=a := by rw [←hA,inv_g f_good ha]
  have hqB : invG f_good t=b := by rw [←hB,inv_g f_good hb]
  unfold Df D0 D
  rw [hqA,hqB]
  change f (a+b)-s-t=f0 (a+b)-s-t
  rw [f_eq_below (by linarith)]

#print axioms Matk.d0_formula
#print axioms Matk.perturbed_physical
#print axioms Matk.inv_comparison
#print axioms Matk.transformed_comparison
#print axioms Matk.small_unchanged

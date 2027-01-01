import Base

noncomputable section
namespace MixedWright
open Set

/-- Subtracting the ordinary linear part normalizes the additive map at 1. -/
def normalize (A : ℝ →+ ℝ) : ℝ →+ ℝ where
  toFun x := A x-A 1*x
  map_zero' := by simp
  map_add' x y := by rw [map_add]; ring

@[simp] theorem normalize_apply (A : ℝ →+ ℝ) (x : ℝ) :
    normalize A x=A x-A 1*x := rfl

@[simp] theorem normalize_one (A : ℝ →+ ℝ) : normalize A 1=0 := by
  simp

/-- A normalized additive map bounded around zero vanishes. The proof uses
rational density and integer amplification, not a regularity premise on f. -/
theorem normalized_additive_zero_of_bounded
    (A : ℝ →+ ℝ) (h1 : A 1=0) {r C : ℝ} (hr : 0 < r)
    (hbd : ∀ x : ℝ, |x| ≤ r → |A x| ≤ C) : A=0 := by
  have hrat : ∀ q : ℚ, A (q:ℝ)=0 := by
    intro q
    have H := map_ratCast_smul A ℝ ℝ q (1:ℝ)
    simpa [smul_eq_mul,h1] using H
  ext x
  change A x=0
  by_contra hx
  have hpos : 0 < |A x| := abs_pos.mpr hx
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (C/|A x|))
  have hn0 : 0 < (n:ℝ) := lt_trans (by norm_num) ((le_max_left _ _).trans_lt hn)
  have hnLarge : C < (n:ℝ)*|A x| := (div_lt_iff₀ hpos).1 ((le_max_right _ _).trans_lt hn)
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show x-r/(n:ℝ)<x by
    linarith [div_pos hr hn0])
  have hxq : 0 ≤ x-(q:ℝ) := sub_nonneg.mpr hq2.le
  have hsmall : |(n:ℝ)*(x-(q:ℝ))| ≤ r := by
    rw [abs_of_nonneg (mul_nonneg hn0.le hxq)]
    have H := (lt_div_iff₀ hn0).1 (show x-(q:ℝ) < r/(n:ℝ) by linarith)
    nlinarith
  have hA : A ((n:ℝ)*(x-(q:ℝ)))=(n:ℝ)*A x := by
    rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,map_sub,hrat q,sub_zero]
  have H := hbd ((n:ℝ)*(x-(q:ℝ))) hsmall
  rw [hA,abs_mul,abs_of_nonneg hn0.le] at H
  exact (not_lt_of_ge H) hnLarge

/-- Two locally bounded normalized corrections agree on the entire real line
as soon as their domains overlap in a nonempty open set. -/
theorem normalized_corrections_agree {J K : Set ℝ} {f : ℝ → ℝ}
    (hJ : IsOpen J) (hK : IsOpen K) (hp : (J∩K).Nonempty)
    {A B : ℝ →+ ℝ} (hA1 : A 1=0) (hB1 : B 1=0)
    (hA : SegmentBounded J (fun x => f x-A x))
    (hB : SegmentBounded K (fun x => f x-B x)) : A=B := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp (hJ.inter hK) p hp
  let r := e/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hends : ∀ z : ℝ, |z-p| ≤ r → z ∈ J∩K := by
    intro z hz
    apply hball
    change dist z p < e
    rw [Real.dist_eq]
    dsimp [r] at hz
    linarith
  have hl := hends (p-r) (by rw [show p-r-p= -r by ring,abs_neg,abs_of_pos hr])
  have hu := hends (p+r) (by rw [show p+r-p=r by ring,abs_of_pos hr])
  obtain ⟨C,hC⟩ := hA (p-r) hl.1 (p+r) hu.1 (by linarith)
  obtain ⟨D,hD⟩ := hB (p-r) hl.2 (p+r) hu.2 (by linarith)
  let F : ℝ →+ ℝ := A-B
  have hF1 : F 1=0 := by simp [F,hA1,hB1]
  have hFbd : ∀ z ∈ Icc (p-r) (p+r), |F z| ≤ C+D := by
    intro z hz
    have hCz := hC z hz
    have hDz := hD z hz
    change |A z-B z| ≤ C+D
    rw [show A z-B z=(f z-B z)-(f z-A z) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hloc : ∀ z : ℝ, |z|≤r → |F z|≤2*(C+D) := by
    intro z hz
    have hz' := abs_le.mp hz
    have hpz : p+z ∈ Icc (p-r) (p+r) := ⟨by linarith [hz'.1],by linarith [hz'.2]⟩
    have hp' : p ∈ Icc (p-r) (p+r) := ⟨by linarith,by linarith⟩
    have HF : F z=F (p+z)-F p := by simp [map_add]
    rw [HF]
    exact (abs_sub _ _).trans (by linarith [hFbd (p+z) hpz,hFbd p hp'])
  have HF := normalized_additive_zero_of_bounded F hF1 hr hloc
  exact sub_eq_zero.mp HF

/-- Restrict the original mixed error to an open bounded piece. -/
theorem uniform_bound_on_window {I : Set ℝ} {f : ℝ → ℝ} {δ ε R : ℝ}
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (hR : 0 < R) (hf : Mixed I f δ ε) :
    WrightBound (I∩Ioo (-R) R) f (4*δ+2*ε*R+1) := by
  intro x hx y hy t ht ht1
  have hw := hf x hx.1 y hy.1 t ht ht1
  have habs : |x-y| ≤ 2*R := abs_le.mpr
    ⟨by have := hx.2.1; have := hy.2.2; linarith,
      by have := hy.2.1; have := hx.2.2; linarith⟩
  have hquarter : 4*t*(1-t) ≤ 1 := by nlinarith [sq_nonneg (2*t-1)]
  have ht4 : 4*ε*t*(1-t) ≤ ε := by
    have H := mul_le_mul_of_nonneg_left hquarter he
    linarith
  have H1 := mul_le_mul_of_nonneg_right ht4 (abs_nonneg (x-y))
  have H2 := mul_le_mul_of_nonneg_left habs he
  linarith

/-- Mrowiec and Ng are used only on a bounded open window, then normalized.
The boundedness of the convex part on every internal segment is proved above. -/
theorem local_correction
    (mrowiec : Mrowiec2003) (ng : Ng1987)
    {I : Set ℝ} {f : ℝ → ℝ} {δ ε R : ℝ}
    (hI : IsOpen I) (hc : Convex ℝ I)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (hR : 0 < R)
    (hJ : (I∩Ioo (-R) R).Nonempty) (hf : Mixed I f δ ε) :
    ∃ (A : ℝ →+ ℝ), A 1=0 ∧ SegmentBounded (I∩Ioo (-R) R) (fun x => f x-A x) := by
  let J := I∩Ioo (-R) R
  have hJo : IsOpen J := hI.inter isOpen_Ioo
  have hJc : Convex ℝ J := hc.inter (convex_Ioo _ _)
  let B := 4*δ+2*ε*R+1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨v,C,hv,hC⟩ := mrowiec J f B hJo hJc hJ hB (uniform_bound_on_window hd he hR hf)
  obtain ⟨A,g,hg,hag⟩ := ng J v hJo hJc hJ hv
  refine ⟨normalize A,normalize_one A,?_⟩
  intro a ha b hb hab
  obtain ⟨D,hD⟩ := convex_segmentBounded hg a ha b hb hab
  let M := max |a| |b|
  refine ⟨C+D+|A 1| * M,?_⟩
  intro x hx
  have hxJ := hJc.ordConnected.out ha hb hx
  have hxa : |x| ≤ M := by
    apply abs_le.mpr
    constructor
    · have hma : |a| ≤ M := le_max_left _ _
      linarith [hx.1,neg_abs_le a]
    · have hmb : |b| ≤ M := le_max_right _ _
      linarith [hx.2,le_abs_self b]
  change |f x-normalize A x| ≤ C+D+|A 1| * M
  rw [normalize_apply,show f x-(A x-A 1*x)=(f x-v x)+(g x+A 1*x) by linarith [hag x hxJ]]
  have h1 : |(f x-v x)+(g x+A 1*x)| ≤ |f x-v x| + |g x+A 1*x| := by
    simpa only [sub_neg_eq_add,abs_neg] using abs_sub (f x-v x) (-(g x+A 1*x))
  have h2 : |g x+A 1*x| ≤ |g x| + |A 1*x| := by
    simpa only [sub_neg_eq_add,abs_neg] using abs_sub (g x) (-(A 1*x))
  have h3 := mul_le_mul_of_nonneg_left hxa (abs_nonneg (A 1))
  rw [← abs_mul] at h3
  linarith [hC x hxJ,hD x hx]

/-- Choose one normalized correction on a base window about p.
Every window covering p and a chosen segment agrees by the overlap lemma.
There is no uniform bound on the diameter of I. -/
theorem global_additive_correction
    (mrowiec : Mrowiec2003) (ng : Ng1987)
    {I : Set ℝ} {f : ℝ → ℝ} {δ ε : ℝ}
    (hI : IsOpen I) (hc : Convex ℝ I) (hne : I.Nonempty)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (hf : Mixed I f δ ε) :
    ∃ A : ℝ →+ ℝ, A 1=0 ∧ SegmentBounded I (fun x => f x-A x) := by
  obtain ⟨p,hp⟩ := hne
  let R0 := |p|+1
  have hR0 : 0 < R0 := by dsimp [R0]; positivity
  have hp0 : p ∈ I∩Ioo (-R0) R0 :=
    ⟨hp,by have := le_abs_self p; have := neg_abs_le p; dsimp [R0]; constructor <;> linarith⟩
  obtain ⟨A,hA1,hA⟩ := local_correction mrowiec ng hI hc hd he hR0 ⟨p,hp0⟩ hf
  refine ⟨A,hA1,?_⟩
  intro a ha b hb hab
  let R := |p|+|a|+|b|+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hpR : p ∈ I∩Ioo (-R) R := by
    refine ⟨hp,?_⟩
    dsimp [R]
    constructor <;> linarith [abs_nonneg a,abs_nonneg b,le_abs_self p,neg_abs_le p]
  have haR : a ∈ I∩Ioo (-R) R := by
    refine ⟨ha,?_⟩
    dsimp [R]
    constructor <;> linarith [abs_nonneg p,abs_nonneg b,le_abs_self a,neg_abs_le a]
  have hbR : b ∈ I∩Ioo (-R) R := by
    refine ⟨hb,?_⟩
    dsimp [R]
    constructor <;> linarith [abs_nonneg p,abs_nonneg a,le_abs_self b,neg_abs_le b]
  obtain ⟨A',hA'1,hA'⟩ := local_correction mrowiec ng hI hc hd he hR ⟨p,hpR⟩ hf
  have hEq : A=A' := normalized_corrections_agree (hI.inter isOpen_Ioo)
    (hI.inter isOpen_Ioo) ⟨p,hp0,hpR⟩ hA1 hA'1 hA hA'
  rw [hEq]
  exact hA' a haR b hbR hab

#print axioms normalize_apply
#print axioms normalize_one
#print axioms normalized_additive_zero_of_bounded
#print axioms normalized_corrections_agree
#print axioms uniform_bound_on_window
#print axioms local_correction
#print axioms global_additive_correction
end MixedWright

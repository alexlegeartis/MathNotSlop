import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace MZ
open Real
noncomputable section

def ker (N:ℕ) (s x:ℝ) : ℝ := (Real.sqrt (s-x))^N

def aStar (N:ℕ) : ℝ := (Real.sqrt (2/3))^N

def bStar (N:ℕ) : ℝ := (Real.sqrt (1/3))^N

def coefC (N:ℕ) : ℝ := aStar N /(16*(N:ℝ)*bStar N)

def coefA (N:ℕ) : ℝ := aStar N - coefC N * bStar N

def G (N:ℕ) (s:ℝ) : ℝ := coefA N*ker N s (1/4) - ker N s (1/2) + coefC N*ker N s (3/4)

theorem ker_nonneg (N:ℕ) (s x:ℝ) : 0≤ker N s x := pow_nonneg (Real.sqrt_nonneg _) _

theorem ker_anti (N:ℕ) (s:ℝ) : Antitone (ker N s) := by
  intro x y h
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (sub_le_sub_left h s)) _

theorem ker_zero {N:ℕ} (hN:0<N) {s x:ℝ} (h:s≤x) : ker N s x=0 := by
  unfold ker
  rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h),zero_pow hN.ne']

theorem aStar_pos (N:ℕ) : 0<aStar N := pow_pos (Real.sqrt_pos.2 (by norm_num)) _
theorem bStar_pos (N:ℕ) : 0<bStar N := pow_pos (Real.sqrt_pos.2 (by norm_num)) _

theorem C_pos {N:ℕ} (hN:0<N) : 0<coefC N := by
  unfold coefC
  exact div_pos (aStar_pos _) (mul_pos (mul_pos (by norm_num) (by exact_mod_cast hN)) (bStar_pos _))

theorem CB_eq {N:ℕ} (hN:0<N) : coefC N*bStar N=aStar N/(16*(N:ℝ)) := by
  unfold coefC
  have hn:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
  field_simp [hn,(bStar_pos N).ne']

theorem A_pos {N:ℕ} (hN:0<N) : 0<coefA N := by
  unfold coefA
  rw [CB_eq hN]
  have hn:1≤(N:ℝ):=by exact_mod_cast hN
  have hd:0<16*(N:ℝ):=by positivity
  have hh:aStar N/(16*(N:ℝ))<aStar N:= (div_lt_iff₀ hd).2 (by nlinarith [aStar_pos N])
  linarith

/-- Elementary power deficit estimate on [0,1]. -/
theorem deficit_upper (N:ℕ) {q:ℝ} (hq0:0≤q) (hq1:q≤1) :
    1-q^N ≤ (N:ℝ)*(1-q) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hp : q^N ≤ 1 := pow_le_one₀ hq0 hq1
    have hh := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hq1)
    rw [pow_succ,Nat.cast_succ]
    nlinarith

theorem deficit_lower {N:ℕ} (hN:0<N) {r:ℝ} (hr0:0≤r) (hr1:r≤1) :
    1-r ≤ 1-r^N := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hp := pow_le_one₀ hr0 hr1 (n:=k)
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right hp hr0]

/-- For t∈[0,2/3] the two normalized roots satisfy the universal
deficit comparison. The positive-part operation is built into sqrt. -/
theorem ratio_deficit {N:ℕ} (hN:0<N) {t:ℝ} (ht0:0≤t) (ht1:t≤2/3) :
    1-(Real.sqrt (3*(2*t-1)))^N ≤
      (8*(N:ℝ))*(1-(Real.sqrt ((3/2)*t))^N) := by
  let r:=Real.sqrt ((3/2)*t)
  let q:=Real.sqrt (3*(2*t-1))
  have hr0:0≤r:=Real.sqrt_nonneg _
  have hq0:0≤q:=Real.sqrt_nonneg _
  have hr2:r^2=(3/2)*t:=Real.sq_sqrt (by positivity)
  have hq2:q^2=max (3*(2*t-1)) 0:=Real.sq_sqrt'
  have hr1:r≤1:=by nlinarith [sq_nonneg (r-1)]
  have hq1:q≤1:=by
    have hq2' : q^2≤1:=by rw [hq2]; exact max_le (by linarith) (by norm_num)
    nlinarith [sq_nonneg (q-1)]
  have hqge:q^2≥3*(2*t-1):=by rw [hq2]; exact le_max_left _ _
  have hle:1-q≤8*(1-r):=by
    have h1:1-q≤1-q^2:=by nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq1)]
    have h2:1-q^2≤4*(1-r^2):=by rw [hr2]; linarith
    have h3:4*(1-r^2)≤8*(1-r):=by nlinarith [sq_nonneg (1-r)]
    linarith
  have hn:0≤(N:ℝ):=by positivity
  have hh:=mul_le_mul_of_nonneg_left hle hn
  have hh2:=mul_le_mul_of_nonneg_left (deficit_lower hN hr0 hr1) (show 0≤8*(N:ℝ) by positivity)
  dsimp [r,q] at *
  linarith [deficit_upper N hq0 hq1]

theorem ratio_le {s:ℝ} (h0:1/2≤s) (h1:s≤1) :
    0≤(s-1/2)/(s-1/4) ∧ (s-1/2)/(s-1/4) ≤ 2/3 := by
  have hd:0<s-1/4:=by linarith
  exact ⟨div_nonneg (by linarith) hd.le,(div_le_iff₀ hd).2 (by linarith)⟩

/-- Factor the second kernel by the first at s≥1/2. -/
theorem ker_two {N:ℕ} {s:ℝ} (h:1/2≤s) :
    ker N s (1/2)=ker N s (1/4)*aStar N*(Real.sqrt ((3/2)*((s-1/2)/(s-1/4))))^N := by
  have hd:0<s-1/4:=by linarith
  have he:s-1/2=(s-1/4)*((2/3)*((3/2)*((s-1/2)/(s-1/4)))):=by
    have ht:=mul_div_cancel₀ (s-1/2) hd.ne'
    calc
      s-1/2=(s-1/4)*((s-1/2)/(s-1/4)):=ht.symm
      _ = _ := by ring
  unfold ker aStar
  conv_lhs => rw [he, Real.sqrt_mul hd.le,Real.sqrt_mul (show 0≤(2:ℝ)/3 by norm_num)]
  simp only [mul_pow]
  ring

theorem ker_three {N:ℕ} {s:ℝ} (h:1/2≤s) :
    ker N s (3/4)=ker N s (1/4)*bStar N*(Real.sqrt (3*(2*((s-1/2)/(s-1/4))-1)))^N := by
  have hd:0<s-1/4:=by linarith
  have he:s-3/4=(s-1/4)*((1/3)*(3*(2*((s-1/2)/(s-1/4))-1))):=by
    have ht:=mul_div_cancel₀ (s-1/2) hd.ne'
    calc
      s-3/4=2*(s-1/2)-(s-1/4):=by ring
      _=2*((s-1/4)*((s-1/2)/(s-1/4)))-(s-1/4):=by rw [ht]
      _ = _ := by ring
  unfold ker bStar
  conv_lhs => rw [he,Real.sqrt_mul hd.le,Real.sqrt_mul (show 0≤(1:ℝ)/3 by norm_num)]
  simp only [mul_pow]
  ring

theorem G_nonneg {N:ℕ} (hN:0<N) {s:ℝ} (hs:s≤1) : 0≤G N s := by
  by_cases h:1/2≤s
  · have hh:=ratio_le h hs
    let r:=Real.sqrt ((3/2)*((s-1/2)/(s-1/4)))
    let q:=Real.sqrt (3*(2*((s-1/2)/(s-1/4))-1))
    have hr: r≤1:=by
      dsimp [r]
      exact (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith [hh.2]⟩
    have hd:0≤1-r^N:=sub_nonneg.mpr (pow_le_one₀ (Real.sqrt_nonneg _) hr)
    have hq:=ratio_deficit hN hh.1 hh.2
    change 1-q^N≤8*(N:ℝ)*(1-r^N) at hq
    have hn:0<(N:ℝ):=by exact_mod_cast hN
    have hb:0<bStar N:=(bStar_pos _)
    have ha:0<aStar N:=(aStar_pos _)
    have hcb:0≤coefC N*bStar N:=mul_nonneg (C_pos hN).le hb.le
    have hc:=mul_le_mul_of_nonneg_left hq hcb
    have he:coefC N*bStar N*(8*(N:ℝ))=aStar N/2:=by rw [CB_eq hN]; field_simp [hn.ne']; ring
    rw [← mul_assoc,he] at hc
    have hmain:0≤aStar N*(1-r^N)-coefC N*bStar N*(1-q^N):=by nlinarith [mul_nonneg ha.le hd]
    have hfac:G N s=ker N s (1/4)*(aStar N*(1-r^N)-coefC N*bStar N*(1-q^N)):=by
      unfold G
      rw [ker_two h,ker_three h]
      change coefA N*ker N s (1/4)-ker N s (1/4)*aStar N*r^N+coefC N*(ker N s (1/4)*bStar N*q^N)=_
      unfold coefA
      ring
    rw [hfac]
    exact mul_nonneg (ker_nonneg ..) hmain
  · have h2:s≤1/2:=le_of_not_ge h
    unfold G
    rw [ker_zero hN h2,ker_zero hN (show s≤3/4 by linarith)]
    simp only [sub_zero,mul_zero,add_zero]
    exact mul_nonneg (A_pos hN).le (ker_nonneg ..)

theorem G_one (N:ℕ) : G N 1=0 := by
  unfold G
  rw [ker_two (show (1:ℝ)/2≤1 by norm_num),ker_three (show (1:ℝ)/2≤1 by norm_num)]
  have h1:(3/2:ℝ)*((1-1/2)/(1-1/4))=1:=by norm_num
  have h2:3*(2*((1-1/2)/(1-1/4))-1)= (1:ℝ):=by norm_num
  rw [h1,h2,Real.sqrt_one,one_pow,mul_one,mul_one]
  unfold coefA
  ring

end
end MZ

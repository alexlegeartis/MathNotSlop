import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace MS
noncomputable section

/-- The probability of the first of two actions. -/
abbrev Prob := Set.Icc (0:ℝ) 1

def avg (p x y : ℝ) : ℝ := p*x+(1-p)*y
def mix (p q A B F G : ℝ) : ℝ := avg p (avg q A B) (avg q F G)

theorem avg_mono {p x y X Y : ℝ} (hp : 0≤p) (hp' : p≤1)
    (hx : x≤X) (hy : y≤Y) : avg p x y ≤ avg p X Y := by
  unfold avg
  exact add_le_add (mul_le_mul_of_nonneg_left hx hp)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp'))

theorem mix_mono {p q A B F G A' B' F' G' : ℝ}
    (hp : 0≤p) (hp' : p≤1) (hq : 0≤q) (hq' : q≤1)
    (hA : A≤A') (hB : B≤B') (hF : F≤F') (hG : G≤G') :
    mix p q A B F G ≤ mix p q A' B' F' G' :=
  avg_mono hp hp' (avg_mono hq hq' hA hB) (avg_mono hq hq' hF hG)

@[simp] theorem avg_same (p x : ℝ) : avg p x x = x := by unfold avg; ring
@[simp] theorem avg_zero (x y : ℝ) : avg 0 x y = y := by simp [avg]
@[simp] theorem avg_one (x y : ℝ) : avg 1 x y = x := by simp [avg]
@[simp] theorem mix_same (p q x : ℝ) : mix p q x x x x = x := by simp [mix]

theorem mix_transpose (p q A B F G : ℝ) :
    mix p q A B F G = mix q p A F B G := by unfold mix avg; ring

theorem avg_add (p a b c d : ℝ) :
    avg p (a+c) (b+d) = avg p a b + avg p c d := by unfold avg; ring
theorem avg_sub (p a b c d : ℝ) :
    avg p (a-c) (b-d) = avg p a b - avg p c d := by unfold avg; ring
theorem avg_smul (p c a b : ℝ) :
    avg p (c*a) (c*b) = c * avg p a b := by unfold avg; ring
theorem mix_add (p q A B F G a b f g : ℝ) :
    mix p q (A+a) (B+b) (F+f) (G+g) = mix p q A B F G + mix p q a b f g := by unfold mix avg; ring
theorem mix_sub (p q A B F G a b f g : ℝ) :
    mix p q (A-a) (B-b) (F-f) (G-g) = mix p q A B F G - mix p q a b f g := by unfold mix avg; ring

/-- The structured local matrix has the same diagonal entry A and off-diagonal
entries B,F no greater than A. The zero-denominator case is constant. -/
def den (A B F : ℝ) := 2*A-B-F
def rowP (A B F : ℝ) : ℝ := if den A B F = 0 then 1/2 else (A-F)/den A B F
def colP (A B F : ℝ) : ℝ := if den A B F = 0 then 1/2 else (A-B)/den A B F

def val (A B F : ℝ) : ℝ := mix (rowP A B F) (colP A B F) A B F A

theorem den_nonneg {A B F : ℝ} (hB : B≤A) (hF : F≤A) : 0≤den A B F := by
  unfold den; linarith

theorem den_zero {A B F : ℝ} (hB : B≤A) (hF : F≤A) (h : den A B F=0) :
    B=A ∧ F=A := by unfold den at h; constructor <;> linarith

theorem row_mem {A B F : ℝ} (hB : B≤A) (hF : F≤A) : rowP A B F ∈ Prob := by
  unfold rowP
  split_ifs with h
  · constructor <;> norm_num
  · have hd := lt_of_le_of_ne (den_nonneg hB hF) (Ne.symm h)
    constructor
    · exact div_nonneg (sub_nonneg.mpr hF) hd.le
    · apply (div_le_iff₀ hd).mpr
      unfold den; linarith

theorem col_mem {A B F : ℝ} (hB : B≤A) (hF : F≤A) : colP A B F ∈ Prob := by
  unfold colP
  split_ifs with h
  · constructor <;> norm_num
  · have hd := lt_of_le_of_ne (den_nonneg hB hF) (Ne.symm h)
    constructor
    · exact div_nonneg (sub_nonneg.mpr hB) hd.le
    · apply (div_le_iff₀ hd).mpr
      unfold den; linarith

theorem row_balance {A B F : ℝ} (hB : B≤A) (hF : F≤A) :
    avg (rowP A B F) A F = avg (rowP A B F) B A := by
  unfold rowP
  split_ifs with h
  · obtain ⟨rfl,rfl⟩ := den_zero hB hF h
    rfl
  · unfold avg
    field_simp [h]
    unfold den
    ring

theorem col_balance {A B F : ℝ} (hB : B≤A) (hF : F≤A) :
    avg (colP A B F) A B = avg (colP A B F) F A := by
  unfold colP
  split_ifs with h
  · obtain ⟨rfl,rfl⟩ := den_zero hB hF h
    rfl
  · unfold avg
    field_simp [h]
    unfold den
    ring

/-- Exact opposite-action equalization, including degenerate cases. -/
theorem row_value {A B F : ℝ} (hB : B≤A) (hF : F≤A) (q : ℝ) :
    mix (rowP A B F) q A B F A = val A B F := by
  rw [mix_transpose]
  unfold val
  rw [mix_transpose (rowP A B F)]
  unfold mix
  rw [row_balance hB hF,avg_same,avg_same]

theorem col_value {A B F : ℝ} (hB : B≤A) (hF : F≤A) (p : ℝ) :
    mix p (colP A B F) A B F A = val A B F := by
  unfold val mix
  rw [col_balance hB hF,avg_same,avg_same]

theorem val_mono {A B F A' B' F' : ℝ}
    (hB : B≤A) (hF : F≤A) (hB' : B'≤A') (hF' : F'≤A')
    (hA : A≤A') (hBB : B≤B') (hFF : F≤F') : val A B F ≤ val A' B' F' := by
  rw [← row_value hB hF (colP A' B' F'),← col_value hB' hF' (rowP A B F)]
  have hp := row_mem hB hF
  have hq := col_mem hB' hF'
  exact mix_mono hp.1 hp.2 hq.1 hq.2 hA hBB hFF hA

theorem val_bounds {A B F l u : ℝ} (hB : B≤A) (hF : F≤A)
    (hlA : l≤A) (hlB : l≤B) (hlF : l≤F) (hu : A≤u) :
    l≤val A B F ∧ val A B F≤u := by
  have hp := row_mem hB hF
  have hq := col_mem hB hF
  exact ⟨by simpa only [mix_same,val] using mix_mono hp.1 hp.2 hq.1 hq.2 hlA hlB hlF hlA,
    by simpa only [mix_same,val] using mix_mono hp.1 hp.2 hq.1 hq.2 hu (hB.trans hu) (hF.trans hu) hu⟩

theorem val_translate {A B F : ℝ} (hB : B≤A) (hF : F≤A) (d : ℝ) :
    val (A+d) (B+d) (F+d) = val A B F + d := by
  rw [← row_value (show B+d≤A+d by linarith) (show F+d≤A+d by linarith) (colP A B F)]
  rw [mix_add,mix_same,col_value hB hF]

theorem val_lipschitz {A B F A' B' F' δ : ℝ}
    (hB : B≤A) (hF : F≤A) (hB' : B'≤A') (hF' : F'≤A')
    (hA : |A-A'|≤δ) (hBB : |B-B'|≤δ) (hFF : |F-F'|≤δ) :
    |val A B F-val A' B' F'|≤δ := by
  rw [abs_le] at hA hBB hFF ⊢
  have h1 := val_mono hB hF (show B'+δ≤A'+δ by linarith) (show F'+δ≤A'+δ by linarith)
    (show A≤A'+δ by linarith) (show B≤B'+δ by linarith) (show F≤F'+δ by linarith)
  have h2 := val_mono hB' hF' (show B+δ≤A+δ by linarith) (show F+δ≤A+δ by linarith)
    (show A'≤A+δ by linarith) (show B'≤B+δ by linarith) (show F'≤F+δ by linarith)
  rw [val_translate hB' hF'] at h1
  rw [val_translate hB hF] at h2
  constructor <;> linarith

end
end MS

import FiniteCert1
import FiniteCert2
namespace Tk
noncomputable section
def L (k : ℕ) : ℝ := (match k with
  | 1=>499999999 | 2=>276393202 | 3=>172673164 | 4=>117472338 | 5=>84888051
  | 6=>64129925 | 7=>50121002 | 8=>40233045 | 9=>32999284 | _=>0)/10^9
def U (k : ℕ) : ℝ := (match k with
  | 1=>500000001 | 2=>276393203 | 3=>172673165 | 4=>117472339 | 5=>84888052
  | 6=>64129926 | 7=>50121003 | 8=>40233046 | 9=>32999285 | _=>0)/10^9
lemma L_pos {k : ℕ} (h : 1≤k) (h' : k≤9) : 0<L k := by
  interval_cases k <;> norm_num [L]
lemma U_pos {k : ℕ} (h : 1≤k) (h' : k≤9) : 0<U k := by
  interval_cases k <;> norm_num [U]
lemma L_positive {k : ℕ} (h : 1≤k) (h' : k≤9) {x : ℝ} (hx : 0≤x) (hx' : x≤L k) :
    0<F k 1 x := by
  let t:=x/L k
  have ht : 0≤t := div_nonneg hx (L_pos h h').le
  have ht1 : t≤1 := (div_le_iff₀ (L_pos h h')).mpr (by simpa)
  have he : x=L k*t := by dsimp [t]; field_simp [ne_of_gt (L_pos h h')]
  rw [he]
  interval_cases k <;> first
  | exact low1 t ht ht1
  | exact low2 t ht ht1
  | exact low3 t ht ht1
  | exact low4 t ht ht1
  | exact low5 t ht ht1
  | exact low6 t ht ht1
  | exact low7 t ht ht1
  | exact low8 t ht ht1
  | exact low9 t ht ht1
lemma U_negative {k : ℕ} (h : 1≤k) (h' : k≤9) : F k 1 (U k)<0 := by
  interval_cases k <;> first
  | exact up1
  | exact up2
  | exact up3
  | exact up4
  | exact up5
  | exact up6
  | exact up7
  | exact up8
  | exact up9
end
end Tk

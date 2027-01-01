import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace DKBellman
noncomputable def G (H B c j : ℝ) := c+B*(j*(2*H-j))
lemma bound (F : ℕ → ℕ → ℝ) (H T : ℕ) (d u v w B c : ℝ)
    (hH : 1 ≤ H) (hT : (T:ℝ) ≤ B*(H:ℝ)^2)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hp : u+v+w=1) (hb : u-v=d) (hm : 1/2 ≤ u+v)
    (hsmall : 8*d*H ≤ 1) (hB : 4 ≤ B) (hc : 0 ≤ c)
    (base : ∀ j, F 0 j ≤ 0)
    (triv : ∀ t j, F t j ≤ t)
    (edge : ∀ t, F t 0 ≤ c → F t 1 ≤ G H B c 1 → F (t+1) 0 ≤ c)
    (step : ∀ t j, 0 < j → j < H →
      F (t+1) j ≤ 1+u*F t (j+1)+v*F t (j-1)+w*F t j) :
    ∀ t ≤ T, ∀ j ≤ H, F t j ≤ G H B c j := by
  have b0 : 0 ≤ B := by linarith
  intro t
  induction t with
  | zero =>
    intro _ j hj
    have l : (j:ℝ) ≤ H := by exact_mod_cast hj
    exact (base j).trans (add_nonneg hc (mul_nonneg b0
      (mul_nonneg (Nat.cast_nonneg j) (by linarith))))
  | succ t ih =>
    intro ht j hj
    have it := ih (show t ≤ T by omega)
    by_cases h : j = H
    · subst j
      have k : ((t+1:ℕ):ℝ) ≤ T := by exact_mod_cast ht
      unfold G
      linarith [triv (t+1) H]
    by_cases z : j = 0
    · subst j
      have hzero : F t 0 ≤ c := by simpa [G] using it 0 (by omega)
      have hone : F t 1 ≤ G H B c 1 := by simpa using it 1 hH
      simpa [G] using edge t hzero hone
    have drift : 1 + B*(2*d*((H:ℝ)-j)-(u+v)) ≤ 0 := by
      have k : 2*d*((H:ℝ)-j)-(u+v) ≤ -1/4 := by
        linarith [mul_nonneg hd (Nat.cast_nonneg (α:=ℝ) j)]
      linarith [mul_le_mul_of_nonneg_left k b0]
    have a := mul_le_mul_of_nonneg_left (it (j+1) (by omega)) hu
    have b := mul_le_mul_of_nonneg_left (it (j-1) (by omega)) hv
    have e := mul_le_mul_of_nonneg_left (it j hj) hw
    rw [Nat.cast_add,Nat.cast_one] at a
    rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one] at b
    have r := step t j (by omega) (by omega)
    have q := congrArg (fun y : ℝ => y*G H B c j) hp
    have p := congrArg (fun y : ℝ => 2*B*y*((H:ℝ)-j)) hb
    try dsimp only at q p
    unfold G at a b e q ⊢
    linarith only [r,a,b,e,q,p,drift]

lemma killing (H B c d ε x y : ℝ) (he : 0 < ε) (he' : ε ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hc : 1+2*d*B*H ≤ ε*c) (hx : x ≤ c) (hy : y ≤ G H B c 1) :
    1+(1-ε)*((1-d)*x+d*y) ≤ c := by
  have a : (1-d)*x+d*y ≤ c+2*d*B*H := by
    unfold G at hy
    linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hd'),
      mul_le_mul_of_nonneg_left hy hd,mul_nonneg hd hB]
  linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr he'),
    show 0 ≤ ε*d*B*H by positivity]
end DKBellman

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace SP
open Finset
noncomputable section

def frac (x : ℕ → ℝ) (i j k : ℕ) := (x j-x i)/(x k-x i)
def chord (x y : ℕ → ℝ) (i j k : ℕ) :=
  (1-frac x i j k)*y i+frac x i j k*y k-y j
def T (n : ℕ) : Finset (ℕ × ℕ × ℕ) := range (n+1) ×ˢ (range (n+1) ×ˢ range (n+1))
lemma Tmem (n i j k : ℕ) : (i,j,k) ∈ T n ↔ i ≤ n ∧ j ≤ n ∧ k ≤ n := by
  simp [T, Nat.lt_succ_iff]
lemma Tne (n : ℕ) : (T n).Nonempty := ⟨(0,0,0), (Tmem ..).2 (by simp)⟩
def val (x y w : ℕ → ℝ) (p : ℕ × ℕ × ℕ) :=
  if 0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 then
    w p.2.1 * chord x y p.1 p.2.1 p.2.2 else 0
def stat (n : ℕ) (x y w : ℕ → ℝ) := (T n).sup' (Tne n) (val x y w)
lemma stat_nonneg (n : ℕ) (x y w : ℕ → ℝ) : 0 ≤ stat n x y w := by
  have H := Finset.le_sup' (val x y w) ((Tmem n 0 0 0).2 (by simp))
  change 0 ≤ (T n).sup' (Tne n) (val x y w)
  have he : val x y w (0,0,0) = 0 := by simp [val]
  rw [← he]
  exact H
lemma le_stat {n i j k : ℕ} (hi : 0 < i) (hij : i < j) (hjk : j < k) (hk : k ≤ n)
    (x y w : ℕ → ℝ) : w j * chord x y i j k ≤ stat n x y w := by
  have H := Finset.le_sup' (val x y w) ((Tmem n i j k).2 ⟨by omega,by omega,hk⟩)
  change w j * chord x y i j k ≤ (T n).sup' (Tne n) _
  have he : val x y w (i,j,k) = w j * chord x y i j k := by simp [val,hi,hij,hjk]
  rw [← he]
  exact H
lemma stat_le {n : ℕ} {x y w : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i j k : ℕ, 0 < i → i < j → j < k → k ≤ n → w j * chord x y i j k ≤ a) :
    stat n x y w ≤ a := by
  apply Finset.sup'_le
  rintro ⟨i,j,k⟩ hp
  have hk := ((Tmem n i j k).1 hp).2.2
  simp only [val]
  split
  · rename_i hijk
    exact h i j k hijk.1 hijk.2.1 hijk.2.2 hk
  · exact ha
lemma frac_bounds {x : ℕ → ℝ} (hx : ∀ i j, 0 < i → i < j → x i < x j)
    {i j k : ℕ} (hi : 0 < i) (hij : i < j) (hjk : j < k) :
    0 ≤ frac x i j k ∧ frac x i j k ≤ 1 := by
  have a := hx i j hi hij
  have b := hx j k (by omega) hjk
  have c := hx i k hi (hij.trans hjk)
  unfold frac
  exact ⟨div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith : 0 < x k-x i)).2 (by linarith)⟩
lemma frac_repr {x : ℕ → ℝ} (hx : ∀ i j, 0 < i → i < j → x i < x j)
    {i j k : ℕ} (hi : 0 < i) (hij : i < j) (hjk : j < k) :
    (1-frac x i j k)*x i + frac x i j k*x k = x j := by
  unfold frac
  have hn := sub_ne_zero.mpr (ne_of_gt (hx i k hi (hij.trans hjk)))
  field_simp
  ring
lemma chord_sub_self {x y : ℕ → ℝ}
    (hx : ∀ i j, 0 < i → i < j → x i < x j)
    {i j k : ℕ} (hi : 0 < i) (hij : i < j) (hjk : j < k) :
    chord x y i j k = chord x (fun l => y l-x l) i j k := by
  unfold chord
  linarith [frac_repr hx hi hij hjk]
lemma chord_shift (x y : ℕ → ℝ) (b : ℝ) (i j k : ℕ) :
    chord x (fun l => y l+b) i j k = chord x y i j k := by
  unfold chord; ring
lemma chord_affine (x y : ℕ → ℝ) {a b : ℝ} (ha : a ≠ 0) (i j k : ℕ) :
    chord (fun l => a*x l+b) y i j k = chord x y i j k := by
  have h : frac (fun l => a*x l+b) i j k = frac x i j k := by
    unfold frac
    rw [show a*x j+b-(a*x i+b) = a*(x j-x i) by ring,
      show a*x k+b-(a*x i+b) = a*(x k-x i) by ring, mul_div_mul_left _ _ ha]
  simp only [chord,h]
lemma stat_transform (n : ℕ) (x y w : ℕ → ℝ) {a b c : ℝ} (ha : a ≠ 0) :
    stat n (fun l => a*x l+b) (fun l => y l+c) w = stat n x y w := by
  unfold stat
  congr 1
  funext p
  rcases p with ⟨i,j,k⟩
  simp only [val]
  split
  · rw [chord_affine _ _ ha, chord_shift]
  · rfl
lemma chord_error {x y : ℕ → ℝ} (hx : ∀ i j, 0 < i → i < j → x i < x j)
    {i j k : ℕ} (hi : 0 < i) (hij : i < j) (hjk : j < k)
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ l, 0 < l → |y l-x l| ≤ R) :
    chord x y i j k ≤ 2*R := by
  rw [chord_sub_self hx hi hij hjk]
  have h0 := frac_bounds hx hi hij hjk
  have A := abs_le.mp (h i hi); have B := abs_le.mp (h j (by omega)); have C := abs_le.mp (h k (by omega))
  unfold chord
  nlinarith [mul_nonneg (sub_nonneg.mpr h0.2) (sub_nonneg.mpr A.2),
    mul_nonneg h0.1 (sub_nonneg.mpr C.2)]
lemma stat_upper {n : ℕ} {x y w : ℕ → ℝ} {R M : ℝ}
    (hx : ∀ i j, 0 < i → i < j → x i < x j)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (h : ∀ l, 0 < l → |y l-x l| ≤ R)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ M) :
    stat n x y w ≤ 2*M*R := by
  apply stat_le (by positivity)
  intro i j k hi hij hjk hk
  calc w j * chord x y i j k ≤ w j * (2*R) :=
        mul_le_mul_of_nonneg_left (chord_error hx hi hij hjk hR h) (hw j).1
    _ ≤ M*(2*R) := mul_le_mul_of_nonneg_right (hw j).2 (by positivity)
    _ = _ := by ring
lemma stat_mono {n m : ℕ} (h : n ≤ m) (x y w : ℕ → ℝ) :
    stat n x y w ≤ stat m x y w := by
  apply stat_le (stat_nonneg ..)
  intro i j k hi hij hjk hk
  exact le_stat hi hij hjk (hk.trans h) x y w
end
end SP

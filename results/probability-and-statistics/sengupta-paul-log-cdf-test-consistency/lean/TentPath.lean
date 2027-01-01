import TestLaw
import ArrivalLimits
import TentLaw
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace SP
noncomputable section

lemma concave_error {x y : ℕ→ℝ} {i j k : ℕ}
    (hi : 0 < x i) (hij : x i < x j) (hjk : x j < x k)
    {R : ℝ} (hR : 0 ≤ R) (ei : |y i-Real.log (x i)|≤R)
    (ej : |y j-Real.log (x j)|≤R) (ek : |y k-Real.log (x k)|≤R) :
    chord x y i j k ≤ 2*R := by
  let t := frac x i j k
  have hd : 0 < x k-x i := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
  have he : (1-t)*x i+t*x k = x j := by dsimp [t,frac]; field_simp <;> ring
  have H := strictConcaveOn_log_Ioi.concaveOn.2 (show x i∈Ioi (0:ℝ) from hi)
    (show x k∈Ioi (0:ℝ) from hi.trans (hij.trans hjk)) (show 0 ≤ 1-t by linarith) ht0 (show 1-t+t = 1 by ring)
  change (1-t)*Real.log (x i)+t*Real.log (x k) ≤ Real.log ((1-t)*x i+t*x k) at H
  rw [he] at H
  have E1 := abs_le.mp ei
  have E2 := abs_le.mp ej
  have E3 := abs_le.mp ek
  unfold chord
  change (1-t)*y i+t*y k-y j ≤ _
  nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ R-(y i-Real.log (x i)) by linarith),
    mul_nonneg ht0 (show 0 ≤ R-(y k-Real.log (x k)) by linarith)]
lemma tent_strict {e : ℝ} (he : 0 < e) (hs : e ≤ 1/2) : StrictMono (Tent.Q e) := by
  intro u v huv
  by_cases hv : v ≤ 1/2
  · rw [Tent.left (huv.le.trans hv),Tent.left hv]
    exact mul_lt_mul_of_pos_left huv (by linarith)
  · by_cases hu : 1/2 ≤ u
    · rw [Tent.right hu,Tent.right (by linarith)]
      linarith [mul_lt_mul_of_pos_left huv (show 0<1-e by linarith)]
    · have h1 : Tent.Q e u < Tent.Q e (1/2) := by
        rw [Tent.left (le_of_not_ge hu),Tent.left le_rfl]
        exact mul_lt_mul_of_pos_left (lt_of_not_ge hu) (by linarith)
      have h2 : Tent.Q e (1/2) < Tent.Q e v := by
        rw [Tent.right le_rfl,Tent.right (le_of_not_ge hv)]
        linarith [mul_lt_mul_of_pos_left (lt_of_not_ge hv) (show 0<1-e by linarith)]
      exact h1.trans h2
lemma tent_path {e η M : ℝ} (he : 0 < e) (hs : e ≤ 1/2) (hη : 0 ≤ η) (hM : 0 ≤ M)
    {ω : Ω} (hp : ∀ i, 0 < ω i) (hErr : ∀ j, 0 < j → |err (xarr ω) j|≤η)
    {n : ℕ} (hn : 0 < n) {w : ℕ→ℕ→ℝ} (hw : ∀ n j, 1 < j → j < n → 0 ≤ w n j ∧ w n j ≤ M) :
    D (Tent.Q e) w n ω ≤ 2*M*(e+η+|Real.log (gamma ω (n+1)/n)|) := by
  let x := fun j => Tent.Q e (uni ω n j)
  let y := fun j => logRank j-Real.log n
  let R := e+η+|Real.log (gamma ω (n+1)/n)|
  have hx : ∀ i j, 0 < i → i < j → j ≤ n → x i < x j := fun i j _ hij _ =>
    tent_strict he hs (uni_mono hp n hij)
  have xp (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) : 0 < x j := by
    have hu := uni_pos hp (n:=n) hj
    have ht := uni_lt_one hp hjn
    unfold x Tent.Q
    exact add_pos_of_pos_of_nonneg hu (mul_nonneg he.le (le_min hu.le (by linarith)))
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have errb (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) : |y j-Real.log (x j)|≤R := by
    have jp : 0 < (j:ℝ) := by exact_mod_cast hj
    have H := Tent.close he (uni_pos hp (n:=n) hj) (uni_lt_one hp hjn).le
    have E : y j-Real.log (uni ω n j) =
        err (xarr ω) j+Real.log (gamma ω (n+1)/n) := by
      unfold y err xarr logRank uni
      rw [Real.log_div (gamma_pos hp hj).ne' (gamma_pos hp (by omega)).ne',
        Real.log_div (gamma_pos hp (by omega)).ne' np.ne']
      ring
    have F : y j-Real.log (x j) = (y j-Real.log (uni ω n j)) -
        (Real.log (x j)-Real.log (uni ω n j)) := by ring
    rw [F,E]
    have J := abs_sub (err (xarr ω) j+Real.log (gamma ω (n+1)/n)) (Real.log (x j)-Real.log (uni ω n j))
    have K := abs_add_le (err (xarr ω) j) (Real.log (gamma ω (n+1)/n))
    have L : |Real.log (x j)-Real.log (uni ω n j)|≤e := by rw [abs_of_nonneg H.1]; exact H.2
    dsimp [R]
    linarith [hErr j hj]
  change test n x (w n) ≤ _
  rw [test_strict x _ hx]
  have E := stat_transform n x logRank (w n) (a:=1) (b:=0) (c:= -Real.log n) one_ne_zero
  have H : stat n x y (w n) = stat n x logRank (w n) := by
    simpa only [y,one_mul,add_zero,sub_eq_add_neg] using E
  rw [←H]
  change stat n x y (w n) ≤ 2*M*R
  apply stat_le (by dsimp [R]; positivity)
  intro i j k hi hij hjk hk
  have hr : 0 ≤ R := by dsimp [R]; positivity
  have hwj := hw n j (by omega) (by omega)
  calc w n j*chord x y i j k ≤ w n j*(2*R) :=
        mul_le_mul_of_nonneg_left (concave_error (xp i hi (by omega)) (hx i j hi hij (by omega))
          (hx j k (by omega) hjk hk) hr (errb i hi (by omega)) (errb j (by omega) (by omega)) (errb k (by omega) hk)) hwj.1
    _ ≤ M*(2*R) := mul_le_mul_of_nonneg_right hwj.2 (by positivity)
    _ = _ := by ring

end
end SP

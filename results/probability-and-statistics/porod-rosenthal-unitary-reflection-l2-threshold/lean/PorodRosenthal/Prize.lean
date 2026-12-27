import PorodRosenthal.Lower

/-!
# The printed summand and the change of variables
All products here use the unshifted integer labels. The exponent i.val + 1
converts Lean's zero-based index to the prize sheet's one-based sign.
-/

noncomputable section
open Finset Real
namespace PorodRosenthal

variable {n a : ℕ}

/-- Two ways to interpret the negative lower binomial index at n = 2a+1. -/
inductive Endpoint where
  | extract
  | vanish

/-- Used only at nodes z ≤ a. In the ordinary range the top index is
−z − a + n − 2 and the bottom index is n − 2 − 2a. -/
def numerator (mode : Endpoint) (n a : ℕ) (z : ℤ) : ℝ :=
  if n = 2*a+1 then
    match mode with
    | .extract => if z = a then 1 else 0
    | .vanish => 0
  else ((-z - (a : ℤ) + n - 2).toNat.choose (n-2-2*a) : ℝ)

def gapProduct (y : Tuple n) (i : Fin n) : ℝ :=
  (∏ r ∈ Ioi i, ((y.val r : ℝ) - y.val i)) *
  (∏ r ∈ Iio i, ((y.val i : ℝ) - y.val r))

def vandermonde (y : Tuple n) : ℝ :=
  ∏ i, ∏ j ∈ Ioi i, ((y.val j : ℝ) - y.val i)

/-- The alternating fraction on p. 1 of open.pdf. -/
def coefficient (mode : Endpoint) (a : ℕ) (y : Tuple n) : ℝ :=
  ∑ i with y.val i ≤ (a : ℤ),
    (-1 : ℝ)^(i.val+1) * numerator mode n a (y.val i) / gapProduct y i

/-- The literal integer-power summand, including the square of the Vandermonde. -/
def prizeTerm (mode : Endpoint) (a k : ℕ) (y : Tuple n) : ℝ :=
  coefficient mode a y ^ (2*k) * vandermonde y ^ 2

/-- The analogous absolute-power summand for a real k. -/
def absoluteTerm (a : ℕ) (k : ℝ) (y : Tuple n) : ℝ :=
  |coefficient .extract a y| ^ (2*k) * vandermonde y ^ 2

/-- Simultaneous translation is a bijection on the full summation domain. -/
def center (a : ℕ) : Tuple n ≃ Tuple n where
  toFun y := ⟨fun i => y.val i - (a : ℤ), fun _ _ h => sub_lt_sub_right (y.property h) _⟩
  invFun y := ⟨fun i => y.val i + (a : ℤ), fun _ _ h => add_lt_add_left (y.property h) _⟩
  left_inv _ := Subtype.ext (funext fun _ => sub_add_cancel _ _)
  right_inv _ := Subtype.ext (funext fun _ => add_sub_cancel_right _ _)

private lemma gap_pos (y : Tuple n) (i : Fin n) : 0 < gapProduct y i := by
  apply mul_pos
  · exact prod_pos fun r hr => sub_pos.mpr (by exact_mod_cast y.property (mem_Ioi.mp hr))
  · exact prod_pos fun r hr => sub_pos.mpr (by exact_mod_cast y.property (mem_Iio.mp hr))

lemma center_denom (a : ℕ) (y : Tuple n) (i : Fin n) :
    denom (center a y).val univ i = (-1 : ℝ)^(n-1-i.val) * gapProduct y i := by
  have hu : univ.erase i = Ioi i ∪ Iio i := by
    ext r
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Ioi, mem_Iio]
    omega
  have hd : Disjoint (Ioi i) (Iio i) :=
    disjoint_left.mpr (fun _ hi hj => (mem_Ioi.mp hi).not_ge (mem_Iio.mp hj).le)
  have hg (r : Fin n) : ((center a y).val i : ℝ) - (center a y).val r =
      (y.val i : ℝ) - y.val r := by
    change ((y.val i - (a : ℤ) : ℤ) : ℝ) - ((y.val r - (a : ℤ) : ℤ) : ℝ) = _
    push_cast
    ring
  rw [denom, hu, prod_union hd]
  simp_rw [hg]
  have hf : (∏ r ∈ Ioi i, ((y.val i : ℝ) - y.val r)) =
      (-1 : ℝ)^(n-1-i.val) * ∏ r ∈ Ioi i, ((y.val r : ℝ) - y.val i) := by
    rw [← Fin.card_Ioi i, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl (fun _ _ => by ring)
  rw [hf, gapProduct, mul_assoc]

lemma center_weight (a : ℕ) (y : Tuple n) : weight (center a y).val = vandermonde y ^ 2 := by
  have h (i : Fin n) : |denom (center a y).val univ i| = gapProduct y i := by
    rw [center_denom, abs_mul, abs_pow, abs_of_pos (gap_pos _ _)]
    simp
  have he : (∏ i, ∏ r ∈ Iio i, ((y.val i : ℝ) - y.val r)) = vandermonde y := by
    unfold vandermonde
    exact prod_comm' (fun _ _ => by simp)
  unfold weight
  simp_rw [h, gapProduct]
  rw [prod_mul_distrib, he, sq]
  rfl

lemma center_kernel (ha : 2*a+1 ≤ n) (z : ℤ) :
    kernel (n-1-2*a) (z - (a : ℤ)) =
      if z ≤ (a : ℤ) then numerator .extract n a z else 0 := by
  by_cases hz : z ≤ (a : ℤ)
  · rw [if_pos hz, numerator]
    split
    · rename_i he
      simp only [show n-1-2*a = 0 by omega, kernel, sub_eq_zero]
    · rw [show n-1-2*a = n-2-2*a+1 by omega, kernel, if_pos (by omega),
        show (-(z - (a : ℤ))).toNat + (n-2-2*a) = (-z - (a : ℤ) + n - 2).toNat by omega]
  · rw [if_neg hz, kernel_pos_node _ (by omega)]

/-- The common sign is independent of the tuple and of the summation index. -/
lemma center_coefficient (ha : 2*a+1 ≤ n) (y : Tuple n) :
    coefficient .extract a y = (-1 : ℝ)^n * dd (center a y).val univ (kernel (n-1-2*a)) := by
  rw [coefficient, sum_filter, dd, mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [center_denom, show (center a y).val i = y.val i - (a : ℤ) by rfl, center_kernel ha]
  split
  · have h : (-1 : ℝ)^n = (-1 : ℝ)^(i.val+1) * (-1 : ℝ)^(n-1-i.val) := by
      rw [← pow_add, show i.val+1+(n-1-i.val) = n by omega]
    rw [h, ← mul_div_assoc, mul_comm ((-1 : ℝ)^(i.val+1)) ((-1 : ℝ)^(n-1-i.val)), mul_assoc,
      mul_div_mul_left _ _ (by simp : (-1 : ℝ)^(n-1-i.val) ≠ 0)]
  · simp

lemma absoluteTerm_eq (ha : 2*a+1 ≤ n) (k : ℝ) :
    absoluteTerm (n := n) a k = term (n-1-2*a) (2*k) ∘ center a := by
  funext y
  rw [absoluteTerm, center_coefficient ha, abs_mul, abs_pow, Function.comp_apply, term,
    center_weight]
  simp

lemma prizeTerm_eq (a k : ℕ) :
    prizeTerm (n := n) .extract a k = absoluteTerm a (k : ℝ) := by
  funext y
  rw [prizeTerm, absoluteTerm, show (2 : ℝ)*k = ((2*k : ℕ) : ℝ) by push_cast; ring,
    rpow_natCast, (even_two_mul k).pow_abs]

end PorodRosenthal

import Normalize
import Factor
import Multiply
import Mathlib.Algebra.Order.Floor.Semiring

-- Former LowBlock module.
noncomputable section
open scoped ENNReal NNReal
open Filter Set Finset Topology
namespace Sofi

def asH (n : ℕ) (x : Block n) : HBlock n := WithLp.toLp 2 (fun j => x j)

@[simp] theorem asH_apply (n) (x) (j) : asH n x j = x j := rfl

theorem asH_le (n : ℕ) (x : Block n) : ‖asH n x‖ ≤ ‖x‖ := by
  by_cases hx : x=0
  · subst x
    have H : asH n (0 : Block n) = 0 := by ext j; rfl
    simp [H]
  have hN : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let t (j : Fin (dim n)) := |x j| / ‖x‖
  have ht (j) : 0 ≤ t j ∧ t j ≤ 1 := ⟨div_nonneg (abs_nonneg _) hN.le,by
    rw [div_le_one₀ hN]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j⟩
  have ht1 : ∑ j, t j ^ b n = 1 := by
    simp only [t,Real.div_rpow (abs_nonneg _) hN.le,← Finset.sum_div,← block_pow]
    exact div_self (Real.rpow_pos_of_pos hN _).ne'
  have H : ∑ j, t j ^ (2:ℝ) ≤ 1 := by
    refine le_trans (sum_le_sum fun j _ => Real.rpow_le_rpow_of_exponent_ge' (ht j).1 (ht j).2
      (by linarith [b_gt n]) (b_lt n).le) ht1.le
  simp only [Real.rpow_two,t,div_pow,←Finset.sum_div] at H
  have H' := (div_le_one₀ (sq_pos_of_pos hN)).mp H
  have H'' : ‖asH n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [hblock_sq]; simpa using H'
  nlinarith [norm_nonneg (asH n x),norm_nonneg x]

def lowW (n : ℕ) : ℝ := ((2:ℝ) ^ sN n)⁻¹

theorem lowW_pos (n : ℕ) : 0 < lowW n := by unfold lowW; positivity

theorem lowW_sum (n : ℕ) : ∑ j : Fin (dim n), lowW n ^ s n = 1 := by
  have E : ((2:ℝ) ^ sN n) ^ s n = dim n := by
    rw [← dim_scale,Real.rpow_inv_rpow (by positivity) (s_pos n).ne']
  simp [lowW,Real.inv_rpow (by positivity : 0 ≤ (2:ℝ)^sN n),E,(dim_pos n).ne']

def cutoffC (p : ℝ) : ℝ := (2:ℝ) ^ ⌈p⌉₊

theorem cutoffC_ge (p : ℝ) : 1 ≤ cutoffC p := by unfold cutoffC; exact one_le_pow₀ (by norm_num)

theorem lowC_bound {p : ℝ} {n : ℕ} (h : s n < p) : (lowW n)⁻¹ ≤ cutoffC p := by
  unfold lowW cutoffC
  rw [inv_inv]
  apply pow_le_pow_right₀ (by norm_num)
  exact_mod_cast (show (sN n:ℝ) ≤ (⌈p⌉₊ : ℝ) from h.le.trans (Nat.le_ceil p))

end Sofi

-- Former Divide module.
noncomputable section
open scoped ENNReal NNReal
open Filter Set Finset Topology
namespace Sofi

def divideBlock (n : ℕ) (w : Fin (dim n) → ℝ) (x : Block n) : HBlock n :=
  WithLp.toLp 2 (fun j => x j / w j)

@[simp] theorem divideBlock_apply (n) (w) (x) (j) :
    divideBlock n w x j = x j / w j := rfl

theorem divideBlock_zero (n) (w) : divideBlock n w (0 : Block n) = 0 := by
  ext j
  simp

theorem divideBlock_low (n) (x : Block n) :
    ‖divideBlock n (fun _ => lowW n) x‖ ≤ (lowW n)⁻¹ * ‖x‖ := by
  have E : divideBlock n (fun _ => lowW n) x = (lowW n)⁻¹ • asH n x := by
    ext j
    simp [div_eq_mul_inv,mul_comm]
  rw [E,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (lowW_pos n).le)]
  exact mul_le_mul_of_nonneg_left (asH_le n x) (inv_nonneg.mpr (lowW_pos n).le)

theorem divideBlock_cancel (n) (x : Block n) (w : Fin (dim n) → ℝ)
    (hz : ∀ j, w j = 0 → x j = 0) : ∀ j, w j * divideBlock n w x j = x j := by
  intro j
  by_cases h : w j = 0
  · simp [h,hz j h]
  · rw [divideBlock_apply,mul_div_cancel₀ _ h]

theorem divideBlock_high (n : ℕ) (x : Block n) (w v u : Fin (dim n) → ℝ)
    {a : ℝ} (ha : 0 < a) (hw : ∀ j, 0 ≤ w j) (hv : ∀ j, 0 ≤ v j)
    (hb : ∀ j, a * v j ≤ w j) (hu : ∑ j, |u j|^2 ≤ ‖x‖^2)
    (he : ∀ j, v j * u j = x j) :
    ‖divideBlock n w x‖ ≤ ‖x‖ / a ∧ (∀ j, w j = 0 → x j = 0) := by
  have hzero (j) (h : w j = 0) : x j = 0 := by
    have H : v j = 0 := by
      have hh := hb j
      rw [h] at hh
      nlinarith [hv j,ha]
    rw [← he j,H,zero_mul]
  refine ⟨?_,hzero⟩
  have hpoint (j) : |divideBlock n w x j| ≤ |u j| / a := by
    rw [divideBlock_apply,abs_div,abs_of_nonneg (hw j)]
    by_cases hz : w j = 0
    · simp [hz,div_nonneg (abs_nonneg _) ha.le]
    · have hp : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm hz)
      rw [div_le_div_iff₀ hp ha,←he j,abs_mul,abs_of_nonneg (hv j)]
      nlinarith only [mul_le_mul_of_nonneg_right (hb j) (abs_nonneg (u j))]
  have H : ‖divideBlock n w x‖ ^ 2 ≤ (‖x‖ / a)^2 := by
    rw [hblock_sq]
    calc
      _ ≤ ∑ j, (|u j| / a)^2 := by
        apply sum_le_sum
        intro j hj
        gcongr
        exact hpoint j
      _ = (∑ j, |u j|^2) / a^2 := by simp [div_pow,Finset.sum_div]
      _ ≤ ‖x‖^2 / a^2 := div_le_div_of_nonneg_right hu (sq_nonneg _)
      _ = (‖x‖ / a)^2 := (div_pow _ _ _).symm
  nlinarith [norm_nonneg (divideBlock n w x),div_nonneg (norm_nonneg x) ha.le]

end Sofi

-- Former LiftData module.
noncomputable section
open scoped ENNReal NNReal
open Filter Set Finset Topology
namespace Sofi

structure LiftData (p : ℝ) (x : ℕ → X) where
  B : ℝ
  Bpos : 0 < B
  unit : ∀ i, ‖x i‖ / B ≤ 1
  v : ∀ (i n : ℕ), Fin (dim n) → ℝ
  u : ∀ (i n : ℕ), Fin (dim n) → ℝ
  vnonneg : ∀ i n j, 0 ≤ v i n j
  unorm : ∀ i n, ∑ j, |u i n j|^2 ≤ ‖x i n‖^2
  factor_eq : ∀ i n j, v i n j * u i n j = x i n j
  w : ∀ n, Fin (dim n) → ℝ
  wnonneg : ∀ n j, 0 ≤ w n j
  wnorm : ∀ n, ∑ j, w n j ^ s n ≤ 1
  whigh : ∀ n, p ≤ s n → ∀ i j, (‖x i‖ / B) * v i n j ≤ w n j
  wlow : ∀ n, s n < p → ∀ j, w n j = lowW n

theorem b_split (n : ℕ) : b n / s n + b n / 2 = 1 := by
  unfold b
  field_simp [(s_pos n).ne',show s n + 2 ≠ 0 by linarith [s_ge n]]
  <;> ring

theorem chooseLiftData {p : ℝ} (hp : 1 ≤ p) (x : ℕ → X)
    (hx : Summable (fun i => ‖x i‖ ^ p)) : Nonempty (LiftData p x) := by
  classical
  obtain ⟨B,hB,hu,hsum,hTot⟩ := normalize_summable hp x hx
  have H (i n : ℕ) : ∃ v u : Fin (dim n) → ℝ, (∀ j, 0 ≤ v j) ∧ (∑ j, v j ^ s n ≤ 1) ∧
      (∑ j, |u j|^2 ≤ ‖x i n‖^2) ∧ ∀ j, v j * u j = x i n j := by
    refine factor (fun j => x i n j) (b n) (s n) ‖x i n‖ ?_ (s_pos n) (b_split n)
      (norm_nonneg _) (block_pow n (x i n)) ?_
    · linarith [b_gt n]
    · intro hz
      have E : x i n = 0 := norm_eq_zero.mp hz
      funext j
      simp [E]
  choose v u hv hvt hut he using H
  let a i := ‖x i‖ / B
  have ha (i : ℕ) : 0 ≤ a i ∧ a i ≤ 1 := ⟨div_nonneg (norm_nonneg _) hB.le,hu i⟩
  have W (n : ℕ) (hn : p ≤ s n) :
      ∃ w : Fin (dim n) → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j ^ s n ≤ 1) ∧
        ∀ i j, a i * v i n j ≤ w j := by
    obtain ⟨hS,hT⟩ := larger_exponent hp hn a ha hsum hTot
    exact weight_combine (s_pos n) a (fun i => (ha i).1) hS hT (fun i j => v i n j)
      (fun i => hv i n) (fun i => hvt i n)
  choose wHigh hwh hwt hwd using W
  let w (n : ℕ) : Fin (dim n) → ℝ := if h : p ≤ s n then wHigh n h else fun _ => lowW n
  refine ⟨⟨B,hB,hu,v,u,hv,hut,he,w,?_,?_,?_,?_⟩⟩
  · intro n j
    by_cases h : p ≤ s n
    · simpa [w,h] using hwh n h j
    · simp [w,h,(lowW_pos n).le]
  · intro n
    by_cases h : p ≤ s n
    · simpa [w,h] using hwt n h
    · simpa only [w,dif_neg h] using (lowW_sum n).le
  · intro n h i j
    simpa [w,h,a] using hwd n h i j
  · intro n h j
    simp [w,not_le.mpr h]

end Sofi

-- Former Lift module.
noncomputable section
open scoped ENNReal NNReal
open Filter Set Finset Topology
namespace Sofi
namespace LiftData

variable {p : ℝ} {x : ℕ → X} (d : LiftData p x)

def a (i : ℕ) : ℝ := ‖x i‖ / d.B

def K (i : ℕ) : ℝ := cutoffC p / d.a i

theorem a_nonneg (i) : 0 ≤ d.a i := div_nonneg (norm_nonneg _) d.Bpos.le

theorem a_pos {i} (h : x i ≠ 0) : 0 < d.a i := div_pos (norm_pos_iff.mpr h) d.Bpos

theorem K_nonneg (i) : 0 ≤ d.K i :=
  div_nonneg (le_trans zero_le_one (cutoffC_ge p)) (d.a_nonneg i)

def liftedBlock (i n : ℕ) : HBlock n := divideBlock n (d.w n) (x i n)

theorem liftBlock_bound (i n : ℕ) : ‖d.liftedBlock i n‖ ≤ d.K i * ‖x i n‖ := by
  by_cases hx : x i = 0
  · have H : x i n = 0 := by simp [hx]
    simp [liftedBlock,H,divideBlock_zero]
  · have ha := d.a_pos hx
    by_cases hn : p ≤ s n
    · have hH := (divideBlock_high n (x i n) (d.w n) (d.v i n) (d.u i n)
        ha (d.wnonneg n) (d.vnonneg i n) (d.whigh n hn i) (d.unorm i n) (d.factor_eq i n)).1
      refine hH.trans ?_
      unfold K
      rw [div_eq_mul_inv,div_eq_mul_inv]
      nlinarith [mul_nonneg (sub_nonneg.mpr (cutoffC_ge p)) (mul_nonneg (inv_nonneg.mpr ha.le) (norm_nonneg (x i n)))]
    · have E : d.w n = fun _ => lowW n := funext (d.wlow n (lt_of_not_ge hn))
      rw [liftedBlock,E]
      refine (divideBlock_low n (x i n)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (lowC_bound (lt_of_not_ge hn)).trans ?_
      unfold K
      apply (le_div_iff₀ ha).mpr
      exact mul_le_of_le_one_right (le_trans zero_le_one (cutoffC_ge p)) (d.unit i)

theorem w_zero (i n j) (hz : d.w n j = 0) : x i n j = 0 := by
  by_cases hx : x i = 0
  · simp [hx]
  · by_cases hn : p ≤ s n
    · exact (divideBlock_high n (x i n) (d.w n) (d.v i n) (d.u i n)
        (d.a_pos hx) (d.wnonneg n) (d.vnonneg i n) (d.whigh n hn i) (d.unorm i n) (d.factor_eq i n)).2 j hz
    · rw [d.wlow n (lt_of_not_ge hn) j] at hz
      exact False.elim ((lowW_pos n).ne' hz)

theorem lifted_summable (i : ℕ) : Summable (fun n => ‖d.liftedBlock i n‖^2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    ((lp_two_summable (x i)).mul_left ((d.K i)^2))
  intro n
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (d.liftBlock_bound i n) 2

def z (i : ℕ) : H := mkTwo (d.liftedBlock i) (d.lifted_summable i)

def D : H →L[ℝ] X := multiplier d.w d.wnonneg d.wnorm

theorem z_le_K (i : ℕ) : ‖d.z i‖ ≤ d.K i * ‖x i‖ := by
  have h : ‖d.z i‖^2 ≤ (d.K i * ‖x i‖)^2 := by
    rw [lp_two_sq,mul_pow,lp_two_sq,←tsum_mul_left]
    refine Summable.tsum_le_tsum ?_ (lp_two_summable _) ((lp_two_summable (x i)).mul_left ((d.K i)^2))
    intro n
    change ‖d.liftedBlock i n‖^2 ≤ _
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (d.liftBlock_bound i n) 2
  nlinarith [norm_nonneg (d.z i),mul_nonneg (d.K_nonneg i) (norm_nonneg (x i))]

theorem z_bound (i : ℕ) : ‖d.z i‖ ≤ cutoffC p * d.B := by
  refine (d.z_le_K i).trans ?_
  by_cases hx : x i = 0
  · rw [hx,norm_zero,mul_zero]
    exact mul_nonneg (le_trans zero_le_one (cutoffC_ge p)) d.Bpos.le
  · have E : d.K i * ‖x i‖ = cutoffC p * d.B := by
      unfold K a
      field_simp [d.Bpos.ne',norm_ne_zero_iff.mpr hx]
    exact E.le

theorem D_z (i : ℕ) : d.D (d.z i) = x i := by
  apply lp.ext
  funext n
  apply PiLp.ext
  intro j
  change d.w n j * divideBlock n (d.w n) (x i n) j = x i n j
  exact divideBlock_cancel n (x i n) (d.w n) (d.w_zero i n) j

theorem D_bound (z : H) : ‖d.D z‖ ≤ ‖z‖ := multiplier_bound d.w d.wnonneg d.wnorm z

end LiftData

theorem common_lift {p : ℝ} (hp : 1 ≤ p) (x : ℕ → X)
    (hx : Summable (fun i => ‖x i‖ ^ p)) :
    ∃ (D : H →L[ℝ] X) (z : ℕ → H) (M : ℝ), 0 < M ∧ (∀ i, ‖z i‖ ≤ M) ∧
      (∀ y, ‖D y‖ ≤ ‖y‖) ∧ ∀ i, D (z i) = x i := by
  obtain ⟨d⟩ := chooseLiftData hp x hx
  exact ⟨d.D,d.z,cutoffC p*d.B,mul_pos (lt_of_lt_of_le zero_lt_one (cutoffC_ge p)) d.Bpos,
    d.z_bound,d.D_bound,d.D_z⟩

end Sofi

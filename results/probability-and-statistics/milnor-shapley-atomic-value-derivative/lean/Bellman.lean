import Matrix
import Mathlib.Topology.Order.MonotoneConvergence

namespace MS
open Set Filter
open scoped Topology
noncomputable section

/-- Literal parameters of Example 9. -/
structure Param where
  a : ℝ
  e : ℝ
  R : ℝ
  he : 0<e
  hea : e<a
  haR : a<R-1
  irr : Irrational a

def Param.d (P : Param) := P.a-P.e
theorem Param.a_pos (P : Param) : 0<P.a := lt_trans P.he P.hea
theorem Param.d_pos (P : Param) : 0<P.d := sub_pos.mpr P.hea
theorem Param.R_pos (P : Param) : 0<P.R := by linarith [P.a_pos,P.haR]
theorem Param.L_lt (P : Param) : 1+P.a < P.R := by linarith [P.haR]

def Interior (P : Param) (x : ℝ) : Prop := 0<x ∧ x<P.R

structure Profile (P : Param) (f : ℝ→ℝ) : Prop where
  mono : Monotone f
  nonneg : ∀ x, 0≤f x
  le_one : ∀ x, f x≤1
  low : ∀ x≤0, f x=0
  high : ∀ x≥P.R, f x=1

def A (f : ℝ→ℝ) (x : ℝ) := f (x+1)
def B (P : Param) (f : ℝ→ℝ) (x : ℝ) := f (x-P.d)
def F (P : Param) (f : ℝ→ℝ) (x : ℝ) := f (x-P.a)

theorem B_le_A {P : Param} {f : ℝ→ℝ} (hf : Monotone f) (x : ℝ) :
    B P f x ≤ A f x := hf (by unfold Param.d; linarith [P.hea])
theorem F_le_A {P : Param} {f : ℝ→ℝ} (hf : Monotone f) (x : ℝ) :
    F P f x ≤ A f x := hf (by linarith [P.a_pos])

def base (P : Param) (x : ℝ) : ℝ := if P.R≤x then 1 else 0
def T (P : Param) (f : ℝ→ℝ) (x : ℝ) : ℝ :=
  if x≤0 then 0 else if P.R≤x then 1 else val (A f x) (B P f x) (F P f x)

theorem base_profile (P : Param) : Profile P (base P) := by
  constructor
  · intro x y hxy
    unfold base
    split_ifs with h1 h2 h2
    · norm_num
    · exact False.elim (h2 (h1.trans hxy))
    · norm_num
    · norm_num
  · intro x; unfold base; split_ifs <;> norm_num
  · intro x; unfold base; split_ifs <;> norm_num
  · intro x hx; unfold base; rw [if_neg]; linarith [P.R_pos]
  · intro x hx; exact if_pos hx

theorem T_low (P : Param) (f : ℝ→ℝ) {x : ℝ} (hx : x≤0) : T P f x=0 := if_pos hx
theorem T_high (P : Param) (f : ℝ→ℝ) {x : ℝ} (hx : P.R≤x) : T P f x=1 := by
  unfold T
  rw [if_neg (by linarith [P.R_pos]),if_pos hx]
theorem T_inside (P : Param) (f : ℝ→ℝ) {x : ℝ} (hx : Interior P x) :
    T P f x=val (A f x) (B P f x) (F P f x) := by
  unfold T
  rw [if_neg (not_le_of_gt hx.1),if_neg (not_le_of_gt hx.2)]

theorem T_bounds {P : Param} {f : ℝ→ℝ} (hf : Profile P f) (x : ℝ) :
    0≤T P f x ∧ T P f x≤1 := by
  by_cases hx : x≤0
  · rw [T_low P f hx]; norm_num
  by_cases hy : P.R≤x
  · rw [T_high P f hy]; norm_num
  rw [T_inside P f ⟨lt_of_not_ge hx,lt_of_not_ge hy⟩]
  exact val_bounds (B_le_A hf.mono x) (F_le_A hf.mono x)
    (hf.nonneg _) (hf.nonneg _) (hf.nonneg _) (hf.le_one _)

theorem T_mono_function {P : Param} {f : ℝ→ℝ} (hf : Profile P f) :
    Monotone (T P f) := by
  intro x y hxy
  by_cases hx : x≤0
  · rw [T_low P f hx]; exact (T_bounds hf y).1
  by_cases hy : P.R≤y
  · rw [T_high P f hy]; exact (T_bounds hf x).2
  have hxI : Interior P x := ⟨lt_of_not_ge hx,lt_of_le_of_lt hxy (lt_of_not_ge hy)⟩
  have hyI : Interior P y := ⟨lt_of_lt_of_le hxI.1 hxy,lt_of_not_ge hy⟩
  rw [T_inside P f hxI,T_inside P f hyI]
  exact val_mono (B_le_A hf.mono x) (F_le_A hf.mono x) (B_le_A hf.mono y) (F_le_A hf.mono y)
    (hf.mono (by linarith)) (hf.mono (by linarith)) (hf.mono (by linarith))

theorem T_profile {P : Param} {f : ℝ→ℝ} (hf : Profile P f) : Profile P (T P f) :=
  ⟨T_mono_function hf,fun x => (T_bounds hf x).1,fun x => (T_bounds hf x).2,
    fun _ hx => T_low P f hx,fun _ hx => T_high P f hx⟩

theorem T_order {P : Param} {f g : ℝ→ℝ} (hf : Profile P f) (hg : Profile P g)
    (hfg : ∀ x, f x≤g x) (x : ℝ) : T P f x≤T P g x := by
  by_cases hx : x≤0
  · simp [T_low _ _ hx]
  by_cases hy : P.R≤x
  · simp [T_high _ _ hy]
  have hi : Interior P x := ⟨lt_of_not_ge hx,lt_of_not_ge hy⟩
  rw [T_inside _ _ hi,T_inside _ _ hi]
  exact val_mono (B_le_A hf.mono x) (F_le_A hf.mono x) (B_le_A hg.mono x) (F_le_A hg.mono x)
    (hfg _) (hfg _) (hfg _)

def v (P : Param) : ℕ → ℝ → ℝ
  | 0 => base P
  | n+1 => T P (v P n)

theorem v_profile (P : Param) (n : ℕ) : Profile P (v P n) := by
  induction n with
  | zero => exact base_profile P
  | succ n ih => exact T_profile ih

theorem v_le_succ (P : Param) (n : ℕ) (x : ℝ) : v P n x≤v P (n+1) x := by
  induction n generalizing x with
  | zero =>
    change base P x ≤ v P 1 x
    unfold base
    split_ifs with h
    · rw [(v_profile P 1).high x h]
    · exact (v_profile P 1).nonneg x
  | succ n ih => exact T_order (v_profile P n) (v_profile P (n+1)) ih x

theorem v_mono_n (P : Param) (x : ℝ) : Monotone (fun n => v P n x) :=
  monotone_nat_of_le_succ (fun n => v_le_succ P n x)

def w (P : Param) (x : ℝ) : ℝ := ⨆ n, v P n x

theorem v_bdd (P : Param) (x : ℝ) : BddAbove (range (fun n => v P n x)) :=
  ⟨1,by rintro _ ⟨n,rfl⟩; exact (v_profile P n).le_one x⟩

theorem v_le_w (P : Param) (n : ℕ) (x : ℝ) : v P n x≤w P x :=
  le_ciSup (v_bdd P x) n

theorem w_le_of_all (P : Param) (x c : ℝ) (h : ∀ n, v P n x≤c) : w P x≤c :=
  ciSup_le h

theorem w_profile (P : Param) : Profile P (w P) := by
  constructor
  · intro x y hxy
    exact w_le_of_all P x (w P y) (fun n =>
      ((v_profile P n).mono hxy).trans (v_le_w P n y))
  · intro x; exact ((v_profile P 0).nonneg x).trans (v_le_w P 0 x)
  · intro x; exact w_le_of_all P x 1 (fun n => (v_profile P n).le_one x)
  · intro x hx
    apply le_antisymm (w_le_of_all P x 0 (fun n => le_of_eq ((v_profile P n).low x hx)))
    exact ((v_profile P 0).nonneg x).trans (v_le_w P 0 x)
  · intro x hx
    apply le_antisymm (w_le_of_all P x 1 (fun n => (v_profile P n).le_one x))
    have h := v_le_w P 0 x
    rwa [(v_profile P 0).high x hx] at h

theorem v_tendsto_w (P : Param) (x : ℝ) :
    Tendsto (fun n => v P n x) atTop (𝓝 (w P x)) :=
  tendsto_atTop_ciSup (v_mono_n P x) (v_bdd P x)

theorem T_fixed (P : Param) (x : ℝ) : T P (w P) x = w P x := by
  by_cases hx : x≤0
  · rw [T_low _ _ hx,(w_profile P).low x hx]
  by_cases hy : P.R≤x
  · rw [T_high _ _ hy,(w_profile P).high x hy]
  have hi : Interior P x := ⟨lt_of_not_ge hx,lt_of_not_ge hy⟩
  have hL : Tendsto (fun n => val (A (v P n) x) (B P (v P n) x) (F P (v P n) x))
      atTop (𝓝 (val (A (w P) x) (B P (w P) x) (F P (w P) x))) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have eA := (Metric.tendsto_nhds.mp (v_tendsto_w P (x+1))) (δ/2) (by linarith)
    have eB := (Metric.tendsto_nhds.mp (v_tendsto_w P (x-P.d))) (δ/2) (by linarith)
    have eF := (Metric.tendsto_nhds.mp (v_tendsto_w P (x-P.a))) (δ/2) (by linarith)
    filter_upwards [eA,eB,eF] with n ha hb hf
    rw [Real.dist_eq] at ha hb hf ⊢
    exact (val_lipschitz (B_le_A (v_profile P n).mono x) (F_le_A (v_profile P n).mono x)
      (B_le_A (w_profile P).mono x) (F_le_A (w_profile P).mono x)
      ha.le hb.le hf.le).trans_lt (by linarith)
  have he : (fun n => val (A (v P n) x) (B P (v P n) x) (F P (v P n) x)) =
      (fun n => v P (n+1) x) := by
    funext n
    exact (T_inside P (v P n) hi).symm
  rw [he] at hL
  have ht := (v_tendsto_w P x).comp (tendsto_add_atTop_nat 1)
  rw [T_inside _ _ hi]
  exact tendsto_nhds_unique hL ht

end
end MS

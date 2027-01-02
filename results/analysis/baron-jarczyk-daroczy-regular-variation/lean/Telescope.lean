import RVCore
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Index
open Filter Set Topology Finset
namespace Dar
noncomputable section
def count (x : ℝ) : ℕ := ⌊x⌋₊
lemma floor_bounds {x : ℝ} (hx : 2≤x) : x/2≤(count x:ℝ) ∧ (count x:ℝ)≤x := by
  have H := Nat.lt_floor_add_one x
  exact ⟨by unfold count; linarith, Nat.floor_le (by linarith)⟩
lemma floor_ratio : Tendsto (fun x : ℝ=>(count x:ℝ)/x) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
lemma telescope {f : ℝ→ℝ} (h : Equation f) {x : ℝ} (hx : 0<x) (N : ℕ) :
    f x-f (x+N)=∑ n∈range N,f (jump x n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have H := h (x+N) (by positivity)
    rw [sum_range_succ,←ih,Nat.cast_succ,←add_assoc]
    unfold jump
    linarith only [H]
lemma mult_range {x : ℝ} (hx : 2≤x) {n : ℕ} (hn : n<count x) :
    jump x n / x^2 ∈ Icc (1:ℝ) 6 := by
  have xp : 0<x := by linarith
  have hn0 : (0:ℝ)≤n := by positivity
  have hnx : (n:ℝ)≤x := (Nat.cast_le.mpr hn.le).trans (floor_bounds hx).2
  constructor
  · exact (le_div_iff₀ (sq_pos_of_pos xp)).mpr (by simpa using jump_square xp n)
  · apply (div_le_iff₀ (sq_pos_of_pos xp)).mpr
    unfold jump
    have H1 : x+n≤2*x := by linarith
    have H2 : x+n+1≤3*x := by linarith
    have H := mul_le_mul H1 H2 (by positivity) (by positivity : 0≤2*x)
    nlinarith
lemma pow_range {ρ u : ℝ} (hu : u∈Icc (1:ℝ) 6) :
    min 1 ((6:ℝ)^ρ)≤u^ρ ∧ u^ρ≤max 1 ((6:ℝ)^ρ) := by
  by_cases h : 0≤ρ
  · have H := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) hu.1 h
    rw [Real.one_rpow] at H
    exact ⟨(min_le_left _ _).trans H,(Real.rpow_le_rpow (by linarith [hu.1]) hu.2 h).trans (le_max_right _ _)⟩
  · have H := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1) hu.1 (le_of_not_ge h)
    rw [Real.one_rpow] at H
    exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2 (le_of_not_ge h)),H.trans (le_max_left _ _)⟩
lemma sum_bounds (U : UniformInput) {f : ℝ→ℝ} {ρ : ℝ} (hf : Positive f) (hr : Regular f) (hv : RV f ρ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ x in atTop,
      c*(count x:ℝ)*f (x^2)≤∑ n∈range (count x),f (jump x n) ∧
      (∑ n∈range (count x),f (jump x n))≤C*(count x:ℝ)*f (x^2) := by
  let c := min 1 ((6:ℝ)^ρ)/2
  let C := max 1 ((6:ℝ)^ρ)+c
  have hc : 0<c := by unfold c; positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨c,C,hc,hC,?_⟩
  have H := (tendsto_pow_atTop (α:=ℝ) (n:=2) (by decide : (2:ℕ)≠0)).eventually
    (U f ρ hf hr hv 1 6 (by norm_num) (by norm_num) c hc)
  filter_upwards [H,eventually_ge_atTop (2:ℝ)] with x h hx
  have hx0 : 0<x := by linarith
  have hp := hf (x^2) (by positivity)
  have terms (n : ℕ) (hn : n∈range (count x)) : c*f (x^2)≤f (jump x n) ∧ f (jump x n)≤C*f (x^2) := by
    have hM := mult_range hx (mem_range.mp hn)
    have E := h (jump x n / x^2) hM
    have E' := pow_range (ρ:=ρ) hM
    rw [div_mul_cancel₀ _ (pow_pos hx0 2).ne'] at E
    rw [abs_le] at E
    constructor
    · apply (le_div_iff₀ hp).mp
      change c≤f (jump x n)/f (x^2)
      dsimp [c] at E ⊢
      linarith only [E.1,E'.1]
    · apply (div_le_iff₀ hp).mp
      change f (jump x n)/f (x^2)≤C
      dsimp [C] at *
      linarith only [E.2,E'.2]
  constructor
  · have H := sum_le_sum (fun n hn=>(terms n hn).1)
    simp only [sum_const,card_range,nsmul_eq_mul] at H
    exact (le_of_eq (by ring : c*(count x:ℝ)*f (x^2)=(count x:ℝ)*(c*f (x^2)))).trans H
  · have H := sum_le_sum (fun n hn=>(terms n hn).2)
    simp only [sum_const,card_range,nsmul_eq_mul] at H
    exact H.trans_eq (by ring)
lemma endpoint_ratio (U : UniformInput) {f : ℝ→ℝ} {ρ : ℝ} (hf : Positive f) (hr : Regular f) (hv : RV f ρ) :
    Tendsto (fun x=>f (x+count x)/f x) atTop (𝓝 ((2:ℝ)^ρ)) := by
  have H : Tendsto (fun x : ℝ=>1+(count x:ℝ)/x) atTop (𝓝 2) := by simpa only [one_add_one_eq_two] using (floor_ratio.const_add (1:ℝ))
  have H' : Tendsto (fun x : ℝ=>(1+(count x:ℝ)/x)^ρ) atTop (𝓝 ((2:ℝ)^ρ)) :=
    (Real.continuousAt_rpow_const 2 ρ (Or.inl (by norm_num))).tendsto.comp H
  refine Metric.tendsto_nhds.mpr fun ε hε=>?_
  have E := Metric.tendsto_nhds.mp H' (ε/2) (by positivity)
  filter_upwards [E,U f ρ hf hr hv 1 6 (by norm_num) (by norm_num) (ε/4) (by positivity),eventually_ge_atTop (2:ℝ)] with x hE h hx
  have hx0 : 0<x := by linarith
  have H0 : 1+(count x:ℝ)/x ∈ Icc (1:ℝ) 6 := ⟨by linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) (count x)) hx0.le],
    by linarith [(div_le_one hx0).mpr (floor_bounds hx).2]⟩
  have J := h _ H0
  rw [show (1+(count x:ℝ)/x)*x=x+count x by field_simp <;> ring] at J
  rw [Real.dist_eq] at hE ⊢
  calc
    _ = |(f (x+count x)/f x-(1+(count x:ℝ)/x)^ρ)+((1+(count x:ℝ)/x)^ρ-(2:ℝ)^ρ)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ < ε := by linarith
end
end Dar

import TensorSmooth
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
def PiSpace (d : ℕ) := Fin d → ℝ
def gaussPi (d : ℕ) (x : Fin d → ℝ) : ℝ := ∏ i, Gaus (x i)
def extend (d : ℕ) (f : ℝ → ℝ) (x : ℝ×(Fin d→ℝ)) : ℝ := f x.1*gaussPi d x.2
theorem gaussPi_smoothZero (leib : LeibnizBound) (d : ℕ) : SmoothZero (gaussPi d) := by
  induction d with
  | zero =>
    have heq : gaussPi 0 = fun _ => 1 := by funext x; simp [gaussPi]
    rw [heq]
    letI : Subsingleton (Fin 0 → ℝ) := ⟨fun f g => funext (fun i => Fin.elim0 i)⟩
    letI : Finite (Fin 0→ℝ) := Finite.of_subsingleton
    refine ⟨contDiff_const,fun m => ?_⟩
    rw [Filter.cocompact_eq_bot]
    exact tendsto_bot
  | succ d ih =>
    let e := (Fin.consEquivL ℝ (fun _ : Fin (d+1) => ℝ)).symm
    have hh := smoothZero_equiv e (smoothZero_tensor leib gaus_smoothZero ih)
    have heq : gaussPi (d+1) = ((fun x : ℝ×(Fin d→ℝ) => Gaus x.1*gaussPi d x.2) ∘ e) := by
      funext x
      simp [gaussPi,e,Fin.prod_univ_succ,Function.comp_apply,Fin.tail]
    rw [heq]
    exact hh
theorem extend_smoothZero (leib : LeibnizBound) (d : ℕ) {f : ℝ→ℝ} (hf : SmoothZero f) :
    SmoothZero (extend d f) := smoothZero_tensor leib hf (gaussPi_smoothZero leib d)
theorem Gaus_pos (x : ℝ) : 0 < Gaus x := Real.exp_pos _
theorem gaussPi_pos (d : ℕ) (x : Fin d→ℝ) : 0 < gaussPi d x :=
  Finset.prod_pos fun i _ => Gaus_pos (x i)
theorem gaussPi_le (d : ℕ) (x : Fin d→ℝ) : gaussPi d x ≤ 1 := by
  apply Finset.prod_le_one (fun i _ => (Gaus_pos _).le)
  intro i _
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
theorem extend_bounded (d : ℕ) (β b : ℝ) (x : ℝ×(Fin d→ℝ)) :
    |extend d (g β b) x| ≤ ∑' k, A k := by
  unfold extend
  rw [abs_mul,abs_of_nonneg (gaussPi_pos d x.2).le]
  exact (mul_le_of_le_one_right (abs_nonneg _) (gaussPi_le d x.2)).trans (g_bounded β b x.1)
end
end BCI

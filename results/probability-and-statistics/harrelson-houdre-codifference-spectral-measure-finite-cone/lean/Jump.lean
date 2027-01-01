import MALag
import Compress
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
open scoped BigOperators ComplexConjugate
open MeasureTheory Set
namespace Codiff
noncomputable section

abbrev RVec (m : ℕ) := Fin (m+1)→ℝ
def ofR {m : ℕ} (a : RVec m) : Vec m := fun k => (a k:ℂ)
def jump {m : ℕ} (x : RVec m) : Vec m := fun k => Complex.exp ((x k:ℂ)*Complex.I)-1
def levySize {m : ℕ} (x : RVec m) : ℝ := min 1 (‖x‖^2)

theorem real_ofR {m : ℕ} (a : RVec m) : RealVec (ofR a) := by
  intro k; rfl

theorem circ_jump {m : ℕ} (x : RVec m) : Circ (jump x) := by
  rw [circ_iff_normSq]
  intro k
  simp only [jump,add_sub_cancel, add_comm 1]
  simp [Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I]

theorem continuous_jump {m : ℕ} : Continuous (jump : RVec m → Vec m) := by
  unfold jump; fun_prop

theorem jump_norm_bound {m : ℕ} (x : RVec m) (k : Fin (m+1)) :
    ‖jump x k‖ ≤ 2 ∧ ‖jump x k‖ ≤ ‖x‖ := by
  constructor
  · calc
      ‖jump x k‖ ≤ ‖Complex.exp ((x k:ℂ)*Complex.I)‖+‖(1:ℂ)‖ :=
        norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I,norm_one]; norm_num
  · calc
      ‖jump x k‖ = ‖Complex.exp (Complex.I*(x k:ℂ))-1‖ := by rw [jump,mul_comm]
      _ ≤ ‖x k‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ ≤ ‖x‖ := norm_le_pi_norm x k

theorem levySize_nonneg {m : ℕ} (x : RVec m) : 0≤levySize x := by unfold levySize; positivity

theorem jump_mass_bound {m : ℕ} (x : RVec m) :
    mass (jump x) ≤ 4*(m+1:ℕ)*levySize x := by
  unfold mass
  calc
    ∑ k : Fin (m+1), Complex.normSq (jump x k) ≤ ∑ _k : Fin (m+1), 4*levySize x := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hb1,hb2⟩ := jump_norm_bound x k
      rw [Complex.normSq_eq_norm_sq]
      unfold levySize
      by_cases h : ‖x‖^2 ≤ 1
      · rw [min_eq_right h]
        nlinarith [norm_nonneg (jump x k),norm_nonneg x]
      · rw [min_eq_left (le_of_not_ge h)]
        nlinarith [norm_nonneg (jump x k)]
    _ = _ := by simp; ring

theorem integrable_mass_jump {m : ℕ} {ν : Measure (RVec m)}
    (hν : Integrable levySize ν) : Integrable (fun x => mass (jump x)) ν := by
  refine ((hν.const_mul (4*(m+1:ℕ):ℝ))).mono' 
    (continuous_mass.comp continuous_jump).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _)]
    exact jump_mass_bound x

theorem pair_norm_bound {m : ℕ} (u : Vec m) (i j : Fin (m+1)) :
    ‖u i * conj (u j)‖≤ mass u := by
  rw [norm_mul,Complex.norm_conj]
  have hi := coord_le_mass u i
  have hj := coord_le_mass u j
  rw [Complex.normSq_eq_norm_sq] at hi hj
  nlinarith [sq_nonneg (‖u i‖-‖u j‖)]

theorem lag_norm_bound {m : ℕ} (u : Vec m) (h : ℕ) : ‖lag u h‖≤(m+1:ℕ)*mass u := by
  unfold lag
  calc
    ‖∑ k : Fin (m+1), if hh : k.val+h<m+1 then u k * conj (u ⟨k.val+h,hh⟩) else 0‖
      ≤ ∑ k : Fin (m+1), ‖if hh : k.val+h<m+1 then u k * conj (u ⟨k.val+h,hh⟩) else 0‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k : Fin (m+1), mass u := by
      apply Finset.sum_le_sum
      intro k hk
      split_ifs with hh
      · exact pair_norm_bound u _ _
      · simpa only [norm_zero] using mass_nonneg u
    _ = _ := by simp

theorem integrable_jump_pair {m : ℕ} {ν : Measure (RVec m)}
    (hν : Integrable levySize ν) (i j : Fin (m+1)) :
    Integrable (fun x => jump x i * conj (jump x j)) ν := by
  refine (integrable_mass_jump hν).mono' (by unfold jump; fun_prop) ?_
  exact Filter.Eventually.of_forall fun _ => pair_norm_bound _ _ _

theorem integrable_jump_dat {m : ℕ} {ν : Measure (RVec m)}
    (hν : Integrable levySize ν) : Integrable (fun x => dat (jump x)) ν := by
  refine ((integrable_mass_jump hν).const_mul ((m+1:ℕ):ℝ)).mono'
    (continuous_dat.comp continuous_jump).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (mass_nonneg _))]
    intro h
    exact lag_norm_bound _ _

theorem phase_exists {m : ℕ} {w : Vec m} (hw : Circ w) : ∃ x : RVec m, jump x=w := by
  refine ⟨fun k => Complex.arg (1+w k),?_⟩
  ext k
  have H := (circ_iff_normSq w).mp hw k
  rw [Complex.normSq_eq_norm_sq] at H
  have hn : ‖(1+w k)‖=1 := by nlinarith [norm_nonneg (1+w k)]
  have he := Complex.norm_mul_exp_arg_mul_I (1+w k)
  rw [hn,Complex.ofReal_one,one_mul] at he
  simp [jump,he]

end
end Codiff

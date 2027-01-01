import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
open scoped BigOperators
open Set
namespace Borsuk8

abbrev I := Fin 3
abbrev Vec := I → ℂ
abbrev Mat := I → Vec
abbrev Spec := I → ℝ

noncomputable def ip (u v : Vec) : ℂ := ∑ i, u i * star (v i)
noncomputable def ov (u v : Vec) : ℝ := Complex.normSq (ip u v)
noncomputable def ns (u : Vec) : ℝ := ∑ i, Complex.normSq (u i)
def unit (u : Vec) : Prop := ns u = 1

noncomputable def proj (u : Vec) : Mat := fun i j => u i * star (u j)
noncomputable def idm : Mat := fun i j => if i = j then 1 else 0
noncomputable def sp (a : Spec) (U : Mat) : Mat :=
  fun i j => ∑ k, (a k : ℂ) * proj (U k) i j

def Frame (U : Mat) : Prop :=
  (∀ i j, ip (U i) (U j) = if i = j then 1 else 0) ∧
  (∀ i j, ip (fun k => U k i) (fun k => U k j) = if i = j then 1 else 0)

def Hermitian (A : Mat) : Prop := ∀ i j, A i j = star (A j i)
def Traceless (A : Mat) : Prop := ∑ i, A i i = 0
def V : Set Mat := {A | Hermitian A ∧ Traceless A}
def Sorted (a : Spec) : Prop := a 1 ≤ a 0 ∧ a 2 ≤ a 1 ∧ a 0 + a 1 + a 2 = 0

noncomputable def sq (A B : Mat) : ℝ := ∑ i, ∑ j, Complex.normSq (A i j - B i j)
noncomputable def sqN (A : Mat) : ℝ := sq A 0
noncomputable def X : Set Mat := (fun u : Vec => fun i j => proj u i j - (1/3 : ℂ) * idm i j) '' {u | unit u}
noncomputable def point (u : Vec) : Mat := fun i j => proj u i j - (1/3 : ℂ) * idm i j
noncomputable def K : Set Mat := {A ∈ V | ∀ B ∈ X, sq A B ≤ 2}
def sqBound (S : Set Mat) (d : ℝ) : Prop := ∀ A ∈ S, ∀ B ∈ S, sq A B ≤ d
def SqDiameter (S : Set Mat) (d : ℝ) : Prop :=
  sqBound S d ∧ ∀ t < d, ∃ A ∈ S, ∃ B ∈ S, t < sq A B
def SmallCover (S : Set Mat) (n : ℕ) (d : ℝ) : Prop :=
  ∃ (C : Fin n → Set Mat), S ⊆ ⋃ i, C i ∧ ∀ i, ∃ r < d, sqBound (C i) r

-- Matrix rows are the basis vectors, not the columns.
noncomputable def uact (U : Mat) (A : Mat) : Mat :=
  fun i j => ∑ k, ∑ l, U k i * A k l * star (U l j)

def Invariant (S : Set Mat) : Prop :=
  ∀ A ∈ S, ∀ U, Frame U → uact U A ∈ S

noncomputable def dcoord (a : Spec) : Mat := fun i j => if i = j then (a i : ℂ) else 0

theorem sq_nonneg (A B : Mat) : 0 ≤ sq A B := by
  unfold sq
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))

theorem sq_symm (A B : Mat) : sq A B = sq B A := by
  unfold sq
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.normSq_neg (B i j - A i j), neg_sub]

theorem sq_self (A : Mat) : sq A A = 0 := by simp [sq]

theorem sq_eq_zero {A B : Mat} (h : sq A B = 0) : A = B := by
  funext i j
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))).mp h i (Finset.mem_univ _)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    Complex.normSq_nonneg _)).mp hh j (Finset.mem_univ _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp this)

theorem normSq_star (z : ℂ) : Complex.normSq (star z) = Complex.normSq z :=
  Complex.normSq_conj z

theorem ip_self (u : Vec) : ip u u = (ns u : ℂ) := by
  simp [ip, ns, Complex.mul_conj, Complex.ofReal_sum]

theorem ip_swap (u v : Vec) : ip u v = star (ip v u) := by
  simp [ip, star_sum, star_mul]

theorem ov_symm (u v : Vec) : ov u v = ov v u := by
  rw [ov, ov, ip_swap u v, normSq_star]

theorem frame_unit {U : Mat} (h : Frame U) (i : I) : unit (U i) := by
  have e := h.1 i i
  rw [ip_self] at e
  simpa [unit] using congrArg Complex.re e

theorem ov_frame {U : Mat} (h : Frame U) (i j : I) :
    ov (U i) (U j) = if i = j then 1 else 0 := by
  unfold ov
  rw [h.1]
  split <;> simp

theorem ov_nonneg (u v : Vec) : 0 ≤ ov u v := Complex.normSq_nonneg _

theorem ip_cont : Continuous (fun p : Vec × Vec => ip p.1 p.2) := by
  unfold ip
  fun_prop

theorem ov_cont : Continuous (fun p : Vec × Vec => ov p.1 p.2) :=
  Complex.continuous_normSq.comp ip_cont

theorem ns_cont : Continuous ns := by
  unfold ns
  fun_prop

theorem sq_cont : Continuous (fun p : Mat × Mat => sq p.1 p.2) := by
  unfold sq
  fun_prop

theorem sp_cont : Continuous (fun p : Spec × Mat => sp p.1 p.2) := by
  unfold sp proj
  fun_prop

theorem point_cont : Continuous point := by
  unfold point proj
  fun_prop

theorem V_closed : IsClosed V := by
  have hh : IsClosed {A : Mat | ∀ i j, A i j = star (A j i)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_eq (by fun_prop) (by fun_prop)))
  have ht : IsClosed {A : Mat | ∑ i, A i i = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  exact hh.inter ht

theorem frame_closed : IsClosed {U : Mat | Frame U} := by
  have h1 : IsClosed {U : Mat | ∀ i j, ip (U i) (U j) = if i = j then 1 else 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_iInter (fun j =>
      isClosed_eq (show Continuous (fun U : Mat => ip (U i) (U j)) from
        by unfold ip; fun_prop) continuous_const))
  have h2 : IsClosed {U : Mat | ∀ i j, ip (fun k => U k i) (fun k => U k j) = if i = j then 1 else 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_iInter (fun j =>
      isClosed_eq (show Continuous (fun U : Mat => ip (fun k => U k i) (fun k => U k j)) from
        by unfold ip; fun_prop) continuous_const))
  exact h1.inter h2

theorem unit_closed : IsClosed {u : Vec | unit u} :=
  isClosed_eq ns_cont continuous_const

theorem unit_coord {u : Vec} (hu : unit u) (i : I) : ‖u i‖ ≤ 1 := by
  have h := Finset.single_le_sum (f := fun j => Complex.normSq (u j))
    (fun j _ => Complex.normSq_nonneg (u j)) (Finset.mem_univ i)
  change ns u = 1 at hu
  rw [← ns, hu, Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (u i)]

theorem unit_compact : IsCompact {u : Vec | unit u} := by
  apply (isCompact_univ_pi (fun i : I => isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset unit_closed
  intro u hu
  exact fun i _ => by simpa [Metric.mem_closedBall, dist_zero_right] using unit_coord hu i

theorem frame_compact : IsCompact {U : Mat | Frame U} := by
  apply (isCompact_univ_pi (fun i : I => unit_compact)).of_isClosed_subset frame_closed
  intro U hU
  exact fun i _ => frame_unit hU i

theorem X_compact : IsCompact X := unit_compact.image point_cont

end Borsuk8

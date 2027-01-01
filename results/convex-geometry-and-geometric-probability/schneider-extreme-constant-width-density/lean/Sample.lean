import PairBounds
import Mesh
import PathFace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
open Set
open scoped InnerProductSpace
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def parity (i : ℕ) : Bool := decide (i%2=0)
@[simp] theorem parity_succ (i : ℕ) : parity (i+1)= !parity i := by
  unfold parity
  by_cases h : i%2=0 <;> simp [h,show (i+1)%2 ≠ 0 ↔ i%2=0 by omega,show (i+1)%2=0 ↔ i%2≠0 by omega]
theorem parity_two (i : ℕ) : parity (i+2)=parity i := by
  rw [show i+2=i+1+1 by omega,parity_succ,parity_succ]; simp
theorem signedDir_cont (A : Arc E) (b : Bool) : Continuous (fun t => (signedDir A b t).val) := by
  cases b
  · exact A.smooth.continuous.neg
  · exact A.smooth.continuous
theorem signedTrack_cont {f : U E→E} (hf : Selector f) {A : Arc E}
    (hx : ContDiff ℝ 2 (signedBase f A true)) (b : Bool) (s : ℝ) :
    Continuous (signedTrack f A b s) := by
  exact (signedBase_smooth hf hx b).continuous.add
    ((continuous_const.mul (gap_continuous A.smooth hx)).smul (signedDir_cont A b))

theorem bool_other {a b : Bool} (h : a≠b) : b= !a := by
  cases a <;> cases b <;> simp_all
theorem sample_diameter (T : Bool→ℝ→E) (t : ℕ→ℝ) {N : ℕ} {r d : ℝ} (hr : 0<r)
    (step : ∀ i<N, t i+3*r/2≤t (i+1) ∧ ‖T (parity i) (t i)-T (parity (i+1)) (t (i+1))‖=1)
    (safe : ∀ i≤N, ∀ j≤N, parity i=parity j ∨ d≤|t i-t j| →
      ‖T (parity i) (t i)-T (parity j) (t j)‖<1)
    (loc : ∀ i≤N, ∀ h, 5*r/2≤h → h≤d →
      ‖T (parity i) (t i)-T (!parity i) (t i+h)‖<1) :
    ∀ i≤N, ∀ j≤N, ‖T (parity i) (t i)-T (parity j) (t j)‖≤1 := by
  have mono {i j : ℕ} (hij : i≤j) (hj : j≤N) : t i≤t j := by
    induction j with
    | zero => rw [Nat.le_zero.mp hij]
    | succ j ih =>
      by_cases heq : i=j+1
      · rw [heq]
      have ht := (step j (by omega)).1
      have hh := ih (by omega) (by omega)
      linarith
  have long {i j : ℕ} (hij : i+3≤j) (hj : j≤N) : 5*r/2≤t j-t i := by
    have H1 := (step i (by omega)).1
    have H2 := (step (i+1) (by omega)).1
    have H3 := (step (i+2) (by omega)).1
    have H4 := mono hij hj
    linarith
  have diam' (i j : ℕ) (hi : i≤j) (hj : j≤N) :
      ‖T (parity i) (t i)-T (parity j) (t j)‖≤1 := by
    have hiN := hi.trans hj
    by_cases hbc : parity i=parity j
    · exact (safe i hiN j hj (Or.inl hbc)).le
    · by_cases hgap : d≤ |t i-t j|
      · exact (safe i hiN j hj (Or.inr hgap)).le
      by_cases adj : j=i+1
      · subst j; exact ((step i (by omega)).2).le
      have ge : i+3≤j := by
        by_contra! h
        have h' : j=i ∨ j=i+1 ∨ j=i+2 := by omega
        rcases h' with rfl|rfl|rfl
        · exact hbc rfl
        · exact adj rfl
        · exact hbc (parity_two i).symm
      have H := long ge hj
      have hclose : t j-t i≤d := by
        have hh := mono hi hj
        rw [abs_of_nonpos (sub_nonpos.mpr hh),neg_sub] at hgap
        exact (lt_of_not_ge hgap).le
      have F := loc i hiN (t j-t i) H hclose
      rw [show t i+(t j-t i)=t j by ring] at F
      rw [bool_other hbc]
      exact F.le
  intro i hi j hj
  rcases le_total i j with h|h
  · exact diam' i j h hj
  · rw [norm_sub_rev]; exact diam' j i h hi
end CW

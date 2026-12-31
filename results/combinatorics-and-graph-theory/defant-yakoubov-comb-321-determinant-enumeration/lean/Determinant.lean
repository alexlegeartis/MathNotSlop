import Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace DY
open Finset Function Matrix
noncomputable section

/-- Counting convention for integer-valued binomial entries:
negative top or bottom contributes zero. -/
def zchoose (n k:ℤ) : ℤ :=
  if 0≤n ∧ 0≤k then (Nat.choose n.toNat k.toNat:ℤ) else 0

def barrierMatrix {k:ℕ} (l u:Fin k→ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of (fun i j=>zchoose (u i-l j+1) ((j.val:ℤ)-(i.val:ℤ)+1))

/-- The classical Kreweras determinant, Krattenthaler Theorem 10.7.1,
Eq. (10.41), printed p.614/PDF26. Restricted to nonnegative bounds
inside 0..N, exactly the equivalent horizontal-step height arrays.
Empty paths are handled separately below. -/
def Kreweras : Prop :=
  ∀ (N k:ℕ) (l u:Fin k→ℤ), 0<k → Monotone l→Monotone u→
    (∀j,0≤l j ∧ l j≤u j ∧ u j≤(N:ℤ)) →
    (Fintype.card (BoundedData N k l u):ℤ)=Matrix.det (barrierMatrix l u)

theorem choose_zero_top_nonnegative {k:ℕ} (l u:Fin k→ℤ) (hl:Monotone l)
    (hf:∀ j,l j≤u j) (i j:Fin k)
    (h:(j.val:ℤ)-(i.val:ℤ)+1=0) : 0≤u i-l j+1 := by
  have hj : j ≤ i := by change j.val ≤ i.val; omega
  have hle: l j≤u i:=(hl hj).trans (hf i)
  omega

theorem empty_barrier (N:ℕ) (l u:Fin 0→ℤ) :
    (Fintype.card (BoundedData N 0 l u):ℤ)=Matrix.det (barrierMatrix l u) := by
  let d:BoundedData N 0 l u:=⟨fun j=>Fin.elim0 j,by
    constructor
    · intro a; exact Fin.elim0 a
    · intro a; exact Fin.elim0 a⟩
  haveI : Unique (BoundedData N 0 l u):=
    ⟨⟨d⟩,fun x=>Subtype.ext (funext fun j:Fin 0=>Fin.elim0 j)⟩
  simp

theorem empty_barrier_of (N k:ℕ) (l u:Fin k→ℤ) (hk:k=0) :
    (Fintype.card (BoundedData N k l u):ℤ)=Matrix.det (barrierMatrix l u) := by
  subst k
  exact empty_barrier N l u

def contribution {N} (R:Constraints N) (W:Finset (Label N)) : ℤ := by
  classical
  exact if ∀j,(lower R W j:ℤ)≤upper W j then
    Matrix.det (barrierMatrix (fun j=>(lower R W j:ℤ)) (upper W))
    else 0

theorem contribution_count {N} (R:Constraints N) (W:Finset (Label N)) (hK:Kreweras) :
    (Fintype.card (PosData R W):ℤ)=contribution R W := by
  classical
  rw [Fintype.card_congr (boundedEquiv R W)]
  unfold contribution
  split_ifs with h
  · by_cases hk:W.card=0
    · exact empty_barrier_of N W.card _ _ hk
    · apply hK
      · exact Nat.pos_of_ne_zero hk
      · intro i j hij
        change (lower R W i:ℤ)≤(lower R W j:ℤ)
        exact_mod_cast lower_mono R W hij
      · exact upper_mono W
      · intro j
        exact ⟨by positivity,h j,upper_le W j⟩
  · haveI:=infeasible_empty R W h
    simp

/-- Exact general determinant count, via the classical path theorem
only, for every natural set of generating constraints. -/
theorem determinant_formula {N} (R:Constraints N) (hR:Natural R) (hK:Kreweras) :
    (countGood R:ℤ)=∑W:Finset (Label N),contribution R W := by
  rw [count_decompose R hR]
  push_cast
  apply sum_congr rfl
  intro W _
  exact contribution_count R W hK

/-- Counts of complementary labels at most a, equal to a+1 minus
the count from W in zero-based notation. -/
theorem complement_rank_formula {N} (W:Finset (Label N)) (a:Label N) :
    countLE Wᶜ a=a.val+1-countLE W a := by
  have hc:=countLE_compl W a
  omega

end
end DY

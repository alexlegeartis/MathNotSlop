import Base
import Mathlib.Tactic.Module
namespace Larman
lemma fixed_refl {n : V} (hn : dot n n=1) (k : ℝ) (x : V) :
    refl n k x=x ↔ dot x n=k := by
  constructor
  · intro h
    have H := congrArg (fun y => dot y n) h
    simp only [refl,dot_sub_left,dot_smul_left,hn] at H
    linarith
  · intro h
    simp [refl,h]

lemma half_turn {n m u : V} {k l d : ℝ} (N : Mirror K u d n k)
    (M : Mirror K u d m l) (orth : dot n m=0) (x : V) (hx : dot x u=d) :
    let y := refl m l (refl n k x)
    let z := x - (dot x n-k) • n - (dot x m-l) • m
    (x ∈ K ↔ y ∈ K) ∧ dot y u=d ∧ dot z u=d ∧ dot z n=k ∧ dot z m=l ∧
      y=(2:ℝ) • z - x ∧ (y=x ↔ dot x n=k ∧ dot x m=l) := by
  have E : dot (refl n k x) u=d := (refl_plane N.2.1 k x).trans hx
  have O : dot m n=0 := (dot_comm m n).trans orth
  have B : dot (refl n k x) m=dot x m := refl_plane orth k x
  dsimp only
  refine ⟨(N.2.2 x hx).trans (M.2.2 _ E),(refl_plane M.2.1 l _).trans E,?_,?_,?_,?_,?_⟩
  · simp [N.2.1,M.2.1,hx]
  · simp [N.1,O]
  · simp [M.1,orth]
  · unfold refl at ⊢
    rw [dot_sub_left,dot_smul_left,orth,mul_zero,sub_zero]
    module
  · constructor
    · intro h
      have A := congrArg (fun t => dot t n) h
      have C := congrArg (fun t => dot t m) h
      simp only [refl,dot_sub_left,dot_smul_left,N.1,M.1,orth,O] at A C
      constructor <;> linarith
    · rintro ⟨a,b⟩
      rw [(fixed_refl N.1 k x).mpr a,(fixed_refl M.1 l x).mpr b]
end Larman

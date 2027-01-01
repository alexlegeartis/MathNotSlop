import Product
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace Pietsch
noncomputable section
universe u

variable {𝕜 : Type u} [RCLike 𝕜]
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- At zero-based n this is the exact finite supremum over paper indices
1,…,n+1; the supremum is a maximum. -/
def weightedMax (S:X→L[𝕜] Y)(α:ℝ)(n:ℕ):ℝ:=
  sSup (Set.range (fun i:Fin (n+1)=>((i.val:ℝ)+1)^α*hilb S i.val))

lemma weightedMax_bdd (S:X→L[𝕜] Y)(α:ℝ)(n:ℕ):
    BddAbove (Set.range (fun i:Fin (n+1)=>((i.val:ℝ)+1)^α*hilb S i.val)):=
  (Set.finite_range _).bddAbove

lemma weightedMax_ge (S:X→L[𝕜] Y)(α:ℝ){n i:ℕ}(H:i≤n):
    ((i:ℝ)+1)^α*hilb S i≤weightedMax S α n:=by
  exact le_csSup (weightedMax_bdd S α n) ⟨⟨i,Nat.lt_succ_of_le H⟩,rfl⟩

lemma weightedMax_nonneg (S:X→L[𝕜] Y)(α:ℝ)(n:ℕ):0≤weightedMax S α n:=by
  have E:=weightedMax_ge S α (Nat.zero_le n)
  have E':hilb S 0≤weightedMax S α n:=by simpa using E
  exact (hilb_nonneg S 0).trans E'

/-- Sharp power loss 1 in the paper's stated comparison, for α≥1.
The stronger uniform pointwise inequality supplies the estimate directly. -/
theorem power_decay_large (S:X→L[𝕜] Y)(prior:UllrichBound S){α:ℝ}(ha:1≤α)(n:ℕ):
    app S n≤Real.exp α*((n:ℝ)+1)^(1-α)*weightedMax S α n:=by
  let j:ℝ:=(n:ℝ)+1
  have J:0<j:=by dsimp [j];positivity
  have C:0≤j^(1-α):=Real.rpow_nonneg J.le _
  have W:j^α*hilb S n≤weightedMax S α n:=weightedMax_ge S α le_rfl
  have E:j^(1-α)*j^α=j:=by rw [←Real.rpow_add J,show 1-α+α=1 by ring,Real.rpow_one]
  change app S n≤Real.exp α*j^(1-α)*weightedMax S α n
  calc
    _≤Real.exp 1*j*hilb S n:=app_le_linear_hilb S prior n
    _≤Real.exp α*j*hilb S n:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) J.le) (hilb_nonneg _ _)
    _=Real.exp α*j^(1-α)*(j^α*hilb S n):=by calc
      _=Real.exp α*(j^(1-α)*j^α)*hilb S n:=by rw [E]
      _=_:=by ring
    _≤_:=mul_le_mul_of_nonneg_left W (mul_nonneg (Real.exp_pos _).le C)

/-- For 0<α<1, loss α instead of 1 suffices with constant one. -/
theorem power_decay_small (S:X→L[𝕜] Y)(prior:UllrichBound S){α:ℝ}
    (ha:0<α)(hα:α<1)(n:ℕ):app S n≤weightedMax S α n:=by
  calc
    _≤‖S‖:=app_le_norm S n
    _=hilb S 0:=(hilb_zero_eq_norm S prior).symm
    _≤_:=by simpa using weightedMax_ge S α (Nat.zero_le n)

end
end Pietsch

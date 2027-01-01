import Product
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp

namespace Pietsch
noncomputable section
open scoped BigOperators
universe u

variable {𝕜 : Type u} [RCLike 𝕜]
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

def qEndpoint (p:ℝ):ℝ:=p/(p+1)
def PowerSummable (f:ℕ→ℝ)(p:ℝ):Prop:=Summable (fun n=>f n ^ p)
def powerSum (f:ℕ→ℝ)(p:ℝ):ℝ:=∑'n,f n ^ p
def quasiNorm (f:ℕ→ℝ)(p:ℝ):ℝ:=(powerSum f p)^(p⁻¹)
def HilbIdeal (S:X→L[𝕜] Y)(q:ℝ):Prop:=PowerSummable (hilb S) q
def AppIdeal (S:X→L[𝕜] Y)(p:ℝ):Prop:=PowerSummable (app S) p

lemma qEndpoint_pos {p:ℝ}(hp:0<p):0<qEndpoint p:=div_pos hp (by linarith)

lemma qEndpoint_mul {p:ℝ}(hp:0<p):qEndpoint p*p+qEndpoint p=p:=by
  unfold qEndpoint
  field_simp [show p+1≠0 by linarith]

lemma qEndpoint_inv {p:ℝ}(hp:0<p):(qEndpoint p)⁻¹=1+p⁻¹:=by
  unfold qEndpoint
  field_simp [hp.ne',show p+1≠0 by linarith]

lemma powerSum_nonneg {f:ℕ→ℝ}(F:∀n,0≤f n)(p:ℝ):0≤powerSum f p:=
  tsum_nonneg (fun i=>Real.rpow_nonneg (F i) _)

/-- Controlling the weighted sequence at the exact endpoint uses only
monotonicity and the total ℓ^q mass, with no Carleman loss. -/
theorem weighted_hilb_power_le (S:X→L[𝕜] Y){q:ℝ}(hq:0<q)
    (H:HilbIdeal S q)(n:ℕ):
    ((n:ℝ)+1)*(hilb S n)^q≤powerSum (hilb S) q:=by
  have K:(∑i∈Finset.range (n+1),(hilb S n)^q)≤∑i∈Finset.range (n+1),(hilb S i)^q:=by
    apply Finset.sum_le_sum
    intro i hi
    exact Real.rpow_le_rpow (hilb_nonneg S n) (hilb_antitone S (by have:=Finset.mem_range.mp hi;omega)) hq.le
  have T:(∑i∈Finset.range (n+1),(hilb S i)^q)≤powerSum (hilb S) q:=
    Summable.sum_le_tsum _ (fun i hi=>Real.rpow_nonneg (hilb_nonneg S i) _) H
  simpa [Finset.sum_const,Nat.cast_succ,nsmul_eq_mul] using K.trans T

lemma endpoint_factor_identity {p h j:ℝ}(hp:0<p)(hh:0≤h)(hj:0≤j):
    (j*h)^p=(j*h^(qEndpoint p))^p*h^(qEndpoint p):=by
  by_cases E:h=0
  · simp [E,Real.zero_rpow hp.ne',Real.zero_rpow (qEndpoint_pos hp).ne']
  have hpos:0<h:=lt_of_le_of_ne hh (Ne.symm E)
  rw [Real.mul_rpow hj hh,Real.mul_rpow hj (Real.rpow_nonneg hh _),←Real.rpow_mul hh,
    mul_assoc,←Real.rpow_add hpos,qEndpoint_mul hp]

/-- At the endpoint we derive the stronger e^p constant from the
prior pointwise bound, so in particular the pinned e^(p+1) holds. -/
theorem endpoint_power (S:X→L[𝕜] Y)(prior:UllrichBound S){p:ℝ}(hp:0<p)
    (H:HilbIdeal S (qEndpoint p)) :
    AppIdeal S p ∧ powerSum (app S) p≤(Real.exp 1)^p*(powerSum (hilb S) (qEndpoint p))^(p+1):=by
  let q:=qEndpoint p
  let D:=powerSum (hilb S) q
  let C:ℝ:=(Real.exp 1)^p * D^p
  have qpos:0<q:=qEndpoint_pos hp
  have D0:0≤D:=powerSum_nonneg (hilb_nonneg S) _
  have C0:0≤C:=mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) (Real.rpow_nonneg D0 _)
  have L:∀n,(app S n)^p≤C*(hilb S n)^q:=by
    intro n
    have B:=app_le_linear_hilb S prior n
    have Cn:((n:ℝ)+1)*(hilb S n)^q≤D:=weighted_hilb_power_le S qpos H n
    have Dp:(((n:ℝ)+1)*(hilb S n)^q)^p≤D^p:=
      Real.rpow_le_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg (hilb_nonneg S n) _)) Cn hp.le
    calc
      _≤(Real.exp 1*((n:ℝ)+1)*hilb S n)^p:=Real.rpow_le_rpow (app_nonneg S n) B hp.le
      _=(Real.exp 1)^p*((((n:ℝ)+1)*hilb S n)^p):=by
        rw [mul_assoc,Real.mul_rpow (Real.exp_pos _).le (mul_nonneg (by positivity) (hilb_nonneg S n))]
      _=(Real.exp 1)^p*((((n:ℝ)+1)*(hilb S n)^q)^p*(hilb S n)^q):=by
        rw [endpoint_factor_identity hp (hilb_nonneg S n) (show 0≤(n:ℝ)+1 by positivity)]
      _≤C*(hilb S n)^q:=by
        dsimp [C]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Dp (Real.rpow_nonneg (hilb_nonneg S n) _)) (Real.rpow_nonneg (Real.exp_pos _).le _)
  have HS:Summable (fun n=>C*(hilb S n)^q):=H.mul_left C
  have HA:Summable (fun n=>(app S n)^p):=Summable.of_nonneg_of_le
    (fun n=>Real.rpow_nonneg (app_nonneg S n) _) L HS
  refine ⟨HA,?_⟩
  have Z:=HA.tsum_le_tsum L HS
  rw [H.tsum_mul_left] at Z
  change powerSum (app S) p≤C*D at Z
  change powerSum (app S) p≤(Real.exp 1)^p*D^(p+1)
  refine Z.trans_eq ?_
  dsimp [C]
  rw [mul_assoc,Real.rpow_add_of_nonneg D0 hp.le (by norm_num:0≤(1:ℝ)),Real.rpow_one]

end
end Pietsch

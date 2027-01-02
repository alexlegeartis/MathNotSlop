import Binary
import Norm
import FibLim
noncomputable section
open Filter Set Topology
namespace CSS

/-- The actual normalized rows in the source question, for all x in [0,1]. -/
def f (m : ℕ) (x : ℝ) : ℝ := (stern (idx x m):ℝ) / (Nat.fib (m+2):ℝ)

theorem nstep_div_scale (b : Bool) (v : ℝ×ℝ) (n : ℕ) :
    nstep b (v.1/phi^n,v.2/phi^n) =
      ((step b v).1/phi^(n+1),(step b v).2/phi^(n+1)) := by
  rcases v with ⟨a,bv⟩
  cases b <;> simp only [nstep,step,Bool.false_eq_true,if_false,if_true,Prod.mk.injEq,pow_succ] <;>
    constructor <;> field_simp [phi_pos.ne'] <;> ring

theorem run_actual {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    run (digit x) n = ((rpair (idx x n)).1/phi^n,(rpair (idx x n)).2/phi^n) := by
  induction n with
  | zero => simp [run,idx_zero hx h1]
  | succ n ih =>
    rw [run,ih,nstep_div_scale,idx_step hx]
    cases hd : digit x n <;> simp [hd,rpair_even,rpair_odd]

def fibnorm (n : ℕ) : ℝ := (Nat.fib (n+2):ℝ)/phi^n

theorem f_ratio {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    f n x = (run (digit x) n).1 / fibnorm n := by
  rw [run_actual hx h1,fibnorm,f,rpair_first]
  field_simp [phi_pos.ne',(fib_pos n).ne']

theorem f_one (n : ℕ) : f n 1 = (phi^n)⁻¹ / fibnorm n := by
  rw [f,idx_one,stern_pow_two,fibnorm,Nat.cast_one]
  field_simp [phi_pos.ne',(fib_pos n).ne']

theorem f_endpoint_one : Tendsto (fun n : ℕ => f n 1) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (phi^n)⁻¹) atTop (𝓝 0) := by
    simp only [←inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr phi_pos.le) (inv_lt_one_of_one_lt₀ phi_one)
  have hd : Tendsto fibnorm atTop (𝓝 (phi^2 / Real.sqrt 5)) := fib_limit
  simp_rw [f_one]
  change Tendsto ((fun n : ℕ => (phi^n)⁻¹) / fibnorm) atTop (𝓝 0)
  simpa only [zero_div] using h.div hd fib_lim_pos.ne' 

end CSS

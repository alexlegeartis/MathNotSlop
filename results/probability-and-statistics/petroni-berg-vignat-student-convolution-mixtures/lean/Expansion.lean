import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
noncomputable section
open Filter Topology
namespace StudentMix

def time (n:ℕ):ℝ := n+1
lemma time_pos (n:ℕ):0<time n:=by unfold time; positivity
lemma one_le_time (n:ℕ):1≤time n:=by unfold time; linarith [Nat.cast_nonneg (α:=ℝ) n]
lemma time_tendsto : Tendsto time atTop atTop:=by
  unfold time
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
lemma power_low {r:ℝ} (hr:r<0):Tendsto (fun n=>time n^r) atTop (𝓝 0):=by
  simpa only [neg_neg,Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr hr)).comp time_tendsto
lemma power_high {r:ℝ} (hr:0<r):Tendsto (fun n=>time n^r) atTop atTop:=
  (tendsto_rpow_atTop hr).comp time_tendsto

-- Integer-step Poincaré expansion, expressed in residual form.
structure Expansion (f:ℕ→ℝ) where
  coefficient:ℕ→ℝ
  residual:ℕ→ℕ→ℝ
  base:residual 0=f
  lim:∀ j,Tendsto (residual j) atTop (𝓝 (coefficient j))
  step:∀ j n,residual (j+1) n=time n*(residual j n-coefficient j)

lemma Expansion.head {f:ℕ→ℝ} (e:Expansion f):Tendsto f atTop (𝓝 (e.coefficient 0)):=by
  exact (e.lim 0).congr' (Filter.Eventually.of_forall (fun n=>congrFun e.base n))

def Expansion.subMul {f g:ℕ→ℝ} (e:Expansion f) (d:Expansion g) (w:ℝ):
    Expansion (fun n=>f n-w*g n) where
  coefficient:=fun j=>e.coefficient j-w*d.coefficient j
  residual:=fun j n=>e.residual j n-w*d.residual j n
  base:=by rw [e.base,d.base]
  lim:=fun j=>(e.lim j).sub (tendsto_const_nhds.mul (d.lim j))
  step:=by intro j n; rw [e.step,d.step]; ring

def Expansion.next {f:ℕ→ℝ} (e:Expansion f) (h:e.coefficient 0=0):
    Expansion (fun n=>time n*f n) where
  coefficient:=fun j=>e.coefficient (j+1)
  residual:=fun j=>e.residual (j+1)
  base:=by funext n; rw [e.step,h,e.base,sub_zero]
  lim:=fun j=>e.lim (j+1)
  step:=by intro j n; exact e.step (j+1) n

def Expansion.congr {f g:ℕ→ℝ} (e:Expansion f) (h:f=g):Expansion g:=h ▸ e

-- Positive finite factor times an unbounded nonnegative factor diverges.
lemma mul_high {f g:ℕ→ℝ} {a:ℝ} (ha:0<a)
    (hf:Tendsto f atTop (𝓝 a)) (hg:Tendsto g atTop atTop):
    Tendsto (fun n=>f n*g n) atTop atTop:=by
  apply tendsto_atTop.2
  intro b
  have Hf:∀ᶠ n in atTop,a/2≤f n:=hf.eventually (Ioi_mem_nhds (show a/2<a by linarith)) |>.mono (fun _ h=>h.le)
  have Hg:∀ᶠ n in atTop,max 0 (b/(a/2))≤g n:=tendsto_atTop.mp hg _
  filter_upwards [Hf,Hg] with n hn hm
  have hg0:0≤g n:=(le_max_left _ _).trans hm
  have hdiv:b/(a/2)≤g n:=(le_max_right _ _).trans hm
  have hb':b≤g n*(a/2):=(div_le_iff₀ (by linarith : 0<a/2)).mp hdiv
  calc b≤g n*(a/2):=hb'
    _≤g n*f n:=mul_le_mul_of_nonneg_left hn hg0
    _=f n*g n:=mul_comm _ _

end StudentMix

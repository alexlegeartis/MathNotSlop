import Expansion
noncomputable section
open Real Filter Topology Finset
namespace StudentMix

-- Exact DLMF 2.1.15 characterization: t^j times the remainder
-- after subtracting the first j coefficients converges to a_j.
def conventionalResidual (f a:ℕ→ℝ) (j n:ℕ):ℝ :=
  time n^j*(f n-∑ i∈range j,a i/time n^i)

lemma conventional_step (f a:ℕ→ℝ) (j n:ℕ):
    conventionalResidual f a (j+1) n=
      time n*(conventionalResidual f a j n-a j):=by
  unfold conventionalResidual
  rw [sum_range_succ,pow_succ]
  field_simp [(time_pos n).ne']
  <;> ring

def Expansion.ofConventional {f:ℕ→ℝ} (a:ℕ→ℝ)
    (h:∀ j,Tendsto (conventionalResidual f a j) atTop (𝓝 (a j))):Expansion f where
  coefficient:=a
  residual:=conventionalResidual f a
  base:=by funext n; simp [conventionalResidual]
  lim:=h
  step:=conventional_step f a

lemma Expansion.residual_eq_conventional {f:ℕ→ℝ} (e:Expansion f) (j n:ℕ):
    e.residual j n=conventionalResidual f e.coefficient j n:=by
  induction j with
  | zero => rw [e.base]; simp [conventionalResidual]
  | succ j ih => rw [e.step,conventional_step,ih]

lemma Expansion.conventional {f:ℕ→ℝ} (e:Expansion f) (j:ℕ):
    Tendsto (conventionalResidual f e.coefficient j) atTop (𝓝 (e.coefficient j)):=
  (e.lim j).congr' (Eventually.of_forall (e.residual_eq_conventional j))

end StudentMix

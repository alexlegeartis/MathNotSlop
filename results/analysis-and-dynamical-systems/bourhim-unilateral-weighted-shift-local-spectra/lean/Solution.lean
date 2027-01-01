import LocalDefs
import AnalyticInput
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Group.InfiniteSum
open Set Filter Finset Polynomial
open scoped ENNReal NNReal Topology
namespace Bourhim
noncomputable section

lemma ev_apply (n : ℕ) (x : H) : ev n x=x n := rfl
lemma vec_coord {a : ℕ→ℂ} (ha : Summable (fun n=>‖a n‖)) (k : ℕ) :
    (∑' n,a n • e n : H) k=a k := by
  have Hs : Summable (fun n=>a n • e n : ℕ→H) := Summable.of_norm (by simpa only [norm_smul,e_norm,mul_one] using ha)
  rw [← ev_apply,ContinuousLinearMap.map_tsum _ Hs]
  rw [tsum_eq_single k]
  · simp [ev_apply,lp.coeFn_smul,smul_eq_mul,e_self]
  · intro j hj
    simp [ev_apply,lp.coeFn_smul,smul_eq_mul,e_ne (Ne.symm hj)]

namespace Weights
variable (W : Weights)
lemma sol0 (x : H) {z : ℂ} (hz : z≠0) : -z*W.formalSol x z 0=x 0 := by
  simp [formalSol,coef,eval_partial]
  field_simp
lemma sol_recur (x : H) {z : ℂ} (hz : z≠0) (n : ℕ) :
    (W.w n:ℂ)*W.formalSol x z n-z*W.formalSol x z (n+1)=x (n+1) := by
  simp only [formalSol,eval_partial,sum_range_succ]
  -- Expand only the outer polyPart polynomial at n+1.
  have hb : (W.beta (n+1):ℂ)=(W.beta n:ℂ)*(W.w n:ℂ) := by rw [beta_succ,Complex.ofReal_mul]
  have hβ : (W.beta (n+1):ℂ)≠0 := by exact_mod_cast (W.beta_pos (n+1)).ne'
  simp only [coef]
  rw [show (n+1+1)=n+2 by omega, pow_succ z (n+1)]
  field_simp [hz,hβ] 
  rw [hb]
  ring

lemma solution (normal : NormalInput) (x : H) (U : Set ℂ) (hU : IsOpen U)
    (hz : ∀ z∈U,z≠0) (b : ℕ→ℝ) (hb : Summable b)
    (hB : ∀ n z,z∈U → ‖W.formalSol x z n‖≤b n) :
    ∃ g : ℂ→H, DifferentiableOn ℂ g U ∧ ∀ z∈U,W.minus z (g z)=x := by
  let f : ℕ→ℂ→H := fun n z=>W.formalSol x z n • e n
  let g : ℂ→H := fun z=>∑' n, f n z
  have hf (n : ℕ) : DifferentiableOn ℂ (f n) U := by
    unfold f
    apply DifferentiableOn.smul_const
    unfold formalSol
    apply DifferentiableOn.neg
    apply DifferentiableOn.div
    · exact (differentiableOn_const _).mul (polyPart (W.coef x) n).differentiableOn
    · exact differentiableOn_id.pow _
    · intro z hz'; exact pow_ne_zero _ (hz z hz')
  refine ⟨g,normal U f b hU hb hf (by intro n z hz'; simpa [f,norm_smul,e_norm] using hB n z hz'),?_⟩
  intro z hz'
  have ha : Summable (fun n=>‖W.formalSol x z n‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>hB n z hz') hb
  have hg (n : ℕ) : g z n=W.formalSol x z n := vec_coord ha n
  apply lp.ext
  funext n
  cases n with
  | zero => rw [minus_zero,hg]; exact W.sol0 x (hz z hz')
  | succ n => rw [minus_succ,hg,hg]; exact W.sol_recur x (hz z hz') n
end Weights
end
end Bourhim

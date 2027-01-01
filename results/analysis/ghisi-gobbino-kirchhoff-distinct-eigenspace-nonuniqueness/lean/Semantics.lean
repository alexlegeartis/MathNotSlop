import Operator
import Answers
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Set Filter Topology
open scoped ContDiff
namespace Kirchhoff
noncomputable section
variable {n:ℕ}
abbrev Euc (n:ℕ) := EuclideanSpace ℝ (Fin n)

def halfLam (lam:Vec n):Vec n := fun i=>Real.sqrt (lam i)
def Ahalf (lam:Vec n) : Euc n →L[ℝ] Euc n := euclidDiag (halfLam lam)

lemma half_sq (lam:Vec n) (hl:∀ i,0≤lam i) :
    (Ahalf lam).comp (Ahalf lam)=euclidDiag lam := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨v,rfl⟩:=(toEuclid (n:=n)).surjective x
  change euclidDiag (halfLam lam) (euclidDiag (halfLam lam) (toEuclid v)) =
    euclidDiag lam (toEuclid v)
  rw [ed_apply,ed_apply,ed_apply]
  apply congrArg toEuclid
  funext i
  unfold diag halfLam
  rw [←mul_assoc,←pow_two,Real.sq_sqrt (hl i)]

lemma half_energy (lam x:Vec n) (hl:∀ i,0≤lam i) :
    ‖Ahalf lam (toEuclid x)‖^2=energy lam x := by
  unfold Ahalf halfLam
  rw [ed_apply,euclid_energy lam x hl]

/-- The Gevrey norm in (2.1),(2.2), including the ordinary Hilbert norm.
The source writes λ_i² for our operator entry lam_i. -/
def gevreyWeight (lam:Vec n) (φ:ℝ→ℝ) (r γ:ℝ) : Vec n :=
  fun i=>Real.sqrt (1+(Real.sqrt (lam i))^(4*γ)*Real.exp (r*φ (Real.sqrt (lam i))))
def gevreySum (lam:Vec n) (φ:ℝ→ℝ) (r γ:ℝ) (x:Vec n) : ℝ :=
  ∑ i,(Real.sqrt (lam i))^(4*γ)*(x i)^2*Real.exp (r*φ (Real.sqrt (lam i)))

lemma gevrey_norm_sq (lam x:Vec n) (φ:ℝ→ℝ) (r γ:ℝ) :
    ‖euclidDiag (gevreyWeight lam φ r γ) (toEuclid x)‖^2=
      (∑ i:Fin n,(x i)^2)+gevreySum lam φ r γ x := by
  rw [ed_apply,euclid_norm]
  unfold normA2 gevreyWeight gevreySum
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring

lemma branch_gevrey {lam a b:Vec n} {m:ℝ→ℝ} {T:ℝ} (B:Branch lam m T a b)
    (φ:ℝ→ℝ) (r γ:ℝ) (j:ℕ) :
    ContDiffOn ℝ (j:ℕ∞ω)
       (fun t=>euclidDiag (gevreyWeight lam φ r γ) (toEuclid (B.f t))) (Icc 0 T) := by
  intro t ht
  exact (weighted_analytic (gevreyWeight lam φ r γ) (B.analytic t ht)).contDiffAt.contDiffWithinAt

/-- Literal finite-dimensional Hilbert-space semantics of a branch,
including the exact nonlinear operator and norm square. -/
def ActualBranch {lam a b:Vec n} {m:ℝ→ℝ} {T:ℝ} (B:Branch lam m T a b):Prop :=
  toEuclid (B.f 0)=toEuclid a ∧ toEuclid (B.g 0)=toEuclid b ∧
  (∀ t∈Icc 0 T,
    AnalyticAt ℝ (fun s=>toEuclid (B.f s)) t ∧
    HasDerivAt (fun s=>toEuclid (B.f s)) (toEuclid (B.g t)) t ∧
    HasDerivAt (fun s=>toEuclid (B.g s))
      ((-m (‖Ahalf lam (toEuclid (B.f t))‖^2)) • euclidDiag lam (toEuclid (B.f t))) t) ∧
  ∀ (φ:ℝ→ℝ) (r γ:ℝ) (j:ℕ),
    ContDiffOn ℝ (j:ℕ∞ω)
       (fun t=>euclidDiag (gevreyWeight lam φ r γ) (toEuclid (B.f t))) (Icc 0 T)

theorem actual_branch {lam a b:Vec n} {m:ℝ→ℝ} {T:ℝ} (hl:∀ i,0≤lam i)
    (B:Branch lam m T a b) : ActualBranch B := by
  refine ⟨by rw [B.f0],by rw [B.g0],?_,branch_gevrey B⟩
  intro t ht
  refine ⟨euclid_analytic (B.analytic t ht),euclid_deriv (B.diff t ht),?_⟩
  rw [half_energy lam (B.f t) hl,ed_apply,←map_smul]
  apply euclid_deriv
  intro i
  have E : (-m (energy lam (B.f t)) • diag lam (B.f t)) i =
      -lam i*m (energy lam (B.f t))*B.f t i := by
    simp only [Pi.smul_apply,smul_eq_mul,diag]
    ring
  rw [E]
  exact B.accel t ht i

def ActualDegenerate {n:ℕ} (lam a b:Vec n) (m:ℝ→ℝ) : Prop :=
  inner ℝ (euclidDiag lam (toEuclid a)) (toEuclid b)=0 ∧
  ‖Ahalf lam (toEuclid b)‖^2 =
    m (‖Ahalf lam (toEuclid a)‖^2)*‖euclidDiag lam (toEuclid a)‖^2

theorem actual_degenerate {lam a b:Vec n} {m:ℝ→ℝ} (hl:∀ i,0≤lam i)
    (h:Degenerate lam a b m) : ActualDegenerate lam a b m := by
  unfold ActualDegenerate
  rw [ed_apply,euclid_dot,half_energy lam b hl,half_energy lam a hl,euclid_norm]
  exact h

def ActualEigen {n:ℕ} (lam x:Vec n) (e:ℝ) : Prop :=
  toEuclid x≠0 ∧ euclidDiag lam (toEuclid x)=e • toEuclid x

lemma actual_eig_iff (lam x:Vec n) (e:ℝ) : ActualEigen lam x e ↔ eig lam x e :=
  (ed_eig lam x e).symm

/-- All operator, branch, nonuniqueness, and regularity requirements of the
finite-dimensional source setting, without postulating an abstract nonlinear solution. -/
def ActualWitness {n:ℕ} {lam a b:Vec n} (W:Nonunique lam a b) : Prop :=
  IsSelfAdjoint (euclidDiag lam) ∧ (∀ x:Euc n, 0 ≤ inner ℝ (euclidDiag lam x) x) ∧
  IsSelfAdjoint (Ahalf lam) ∧ (∀ x:Euc n, 0 ≤ inner ℝ (Ahalf lam x) x) ∧
  (Ahalf lam).comp (Ahalf lam)=euclidDiag lam ∧
  ActualBranch W.u ∧ ActualBranch W.v ∧
  (∀ t∈Ioc 0 W.T,toEuclid (W.u.f t)≠toEuclid (W.v.f t))

theorem actual_witness {lam a b:Vec n} (hl:∀ i,0≤lam i) (W:Nonunique lam a b) :
    ActualWitness W := by
  refine ⟨ed_self lam,ed_nonneg lam hl,ed_self _,ed_nonneg _ (fun i=>Real.sqrt_nonneg _),
    half_sq lam hl,actual_branch hl W.u,actual_branch hl W.v,?_⟩
  intro t ht e
  exact W.distinct t ht (toEuclid.injective e)

end
end Kirchhoff

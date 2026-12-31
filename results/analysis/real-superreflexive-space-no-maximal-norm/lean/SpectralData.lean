import TwoRoots
import Mathlib.Analysis.Normed.Algebra.Spectrum

noncomputable section
namespace MaximalNorm

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- Classical Riesz spectral projectors after Gelfand's singleton-spectrum theorem.
The finite set is the actual spectrum, not a surrogate eigenvalue set. -/
structure SpectralDecomposition (b : B) where
  roots : Finset ℂ
  spec_eq : (roots : Set ℂ) = spectrum ℂ b
  proj : ℂ → B
  idem : ∀ a, proj a * proj a = proj a
  zero_out : ∀ a ∉ roots, proj a = 0
  orthogonal : ∀ a c, a ≠ c → proj a * proj c = 0
  sum_one : ∑ a ∈ roots, proj a = 1
  sum_b : ∑ a ∈ roots, a • proj a = b

/-- Riesz decomposition and Gelfand's theorem for finite spectrum of a
doubly power-bounded invertible element in a complex Banach algebra. -/
def FiniteSpectrumLaw (B : Type*) [NormedRing B] [NormedAlgebra ℂ B] : Prop :=
  ∀ b : Bˣ, (spectrum ℂ (b:B)).Finite →
    (∃ K : ℝ, ∀ n : ℤ, ‖((b^n : Bˣ):B)‖ ≤ K) →
    Nonempty (SpectralDecomposition (b:B))

lemma SpectralDecomposition.sum_on_superset {b : B} (d : SpectralDecomposition b)
    (s : Finset ℂ) (hs : d.roots ⊆ s) :
    (∑ a ∈ s, d.proj a = 1) ∧ (∑ a ∈ s, a • d.proj a = b) := by
  constructor
  · rw [← Finset.sum_subset hs (fun a _ ha => d.zero_out a ha),d.sum_one]
  · rw [← Finset.sum_subset hs (fun a _ ha => by rw [d.zero_out a ha,smul_zero]),d.sum_b]

lemma SpectralDecomposition.two_roots {b : B} (d : SpectralDecomposition b)
    (α β : ℂ) (h : spectrum ℂ b ⊆ {α,β}) :
    (α=β ∧ b=α • (1:B)) ∨
    (α≠β ∧ ∃ Q : B, Q*Q=Q ∧ b=α • (1-Q)+β • Q) := by
  classical
  by_cases hab : α = β
  · subst β
    left
    refine ⟨rfl,?_⟩
    have hs : d.roots ⊆ {α} := by
      intro c hc
      have hh := h (d.spec_eq ▸ (show c ∈ (d.roots : Set ℂ) from hc))
      simpa using hh
    obtain ⟨h1,hb⟩ := d.sum_on_superset _ hs
    simp at h1 hb
    rw [← hb,h1]
  · right
    refine ⟨hab,d.proj β,d.idem β,?_⟩
    have hs : d.roots ⊆ {α,β} := by
      intro c hc
      have hh := h (d.spec_eq ▸ (show c ∈ (d.roots : Set ℂ) from hc))
      simpa using hh
    obtain ⟨h1,hb⟩ := d.sum_on_superset _ hs
    simp [hab] at h1 hb
    have hp : d.proj α = 1-d.proj β := by rw [← h1]; abel
    exact hb.symm.trans (congrArg (fun x : B => α • x + β • d.proj β) hp)

lemma SpectralDecomposition.pow {b : B} (d : SpectralDecomposition b) (n : ℕ) :
    b^n = ∑ a ∈ d.roots, a^n • d.proj a := by
  induction n with
  | zero => simp [d.sum_one]
  | succ n ih =>
    rw [pow_succ b,ih]
    calc
      (∑ a ∈ d.roots, a ^ n • d.proj a) * b =
          (∑ a ∈ d.roots, a ^ n • d.proj a) * (∑ a ∈ d.roots, a • d.proj a) :=
        congrArg (fun x : B => (∑ a ∈ d.roots, a ^ n • d.proj a) * x) d.sum_b.symm
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
        rw [Finset.sum_eq_single a]
        · rw [smul_mul_assoc,mul_smul_comm,d.idem a,smul_smul,pow_succ]
        · intro c hc hca
          rw [smul_mul_assoc,mul_smul_comm,d.orthogonal a c hca.symm,smul_zero,smul_zero]
        · exact fun h => False.elim (h ha)

open scoped Quaternion

lemma spectral_quaternion_bound [NormOneClass B] (b : B) (q : ℍ) (hq : ‖q‖=1)
    (hpow : ∀ n : ℕ, ‖b^n‖ ≤ 1) (d : SpectralDecomposition b)
    (h : spectrum ℂ b ⊆ {rootPlus q,rootMinus q}) :
    ‖b-1‖ ≤ 5 * ‖q-1‖ :=
  quaternion_root_bound b q hq hpow (d.two_roots _ _ h)

def scalarPoly (q : ℍ) (z : ℂ) : ℂ := z*z - (2*q.re : ℝ) • z + 1

lemma scalarPoly_factored (q : ℍ) (hq : ‖q‖=1) (z : ℂ) :
    scalarPoly q z = (z-rootPlus q)*(z-rootMinus q) := by
  have hh := root_product q hq
  have hs := root_sum q
  rw [scalarPoly,Algebra.smul_def]
  change z*z - ((2*q.re:ℝ):ℂ)*z+1 = _
  rw [← hs,← hh]
  ring

lemma scalarPoly_ne (q : ℍ) (hq : ‖q‖=1) (z : ℂ)
    (hz : z ∉ ({rootPlus q,rootMinus q} : Set ℂ)) : scalarPoly q z ≠ 0 := by
  rw [scalarPoly_factored q hq]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hz
  exact mul_ne_zero (sub_ne_zero.mpr hz.1) (sub_ne_zero.mpr hz.2)

def algPoly (q : ℍ) (b : B) : B := b*b - (2*q.re : ℝ) • b + 1

lemma algPoly_factor (q : ℍ) (b : B) (z : ℂ) :
    algPoly q b - scalarPoly q z • (1:B) =
      (b - z • (1:B)) * (b + (z - (2*q.re:ℝ)) • (1:B)) := by
  let a := algebraMap ℂ B z
  let c := algebraMap ℂ B ((2*q.re : ℝ):ℂ)
  have hc : algebraMap ℝ B (2*q.re) = c := by
    exact (IsScalarTower.algebraMap_apply ℝ ℂ B (2*q.re)).symm
  have ha : a*b = b*a := Algebra.commutes z b
  have hcb : c*b = b*c := Algebra.commutes ((2*q.re:ℝ):ℂ) b
  have hca : c*a = a*c := Algebra.commutes ((2*q.re:ℝ):ℂ) a
  have hreal : (2*q.re:ℝ) • b = c*b := by rw [Algebra.smul_def,hc]
  have hscalar : scalarPoly q z • (1:B) = a*a-c*a+1 := by
    rw [Algebra.smul_def,mul_one,scalarPoly,Algebra.smul_def]
    change algebraMap ℂ B (z*z - ((2*q.re:ℝ):ℂ)*z+1) = _
    rw [map_add,map_sub,map_mul,map_mul,map_one]
  have h1 : z • (1:B) = a := by rw [Algebra.smul_def,mul_one]
  have h2 : (z - (2*q.re:ℝ)) • (1:B) = a-c := by rw [Algebra.smul_def,mul_one,map_sub]
  rw [algPoly,hreal,hscalar,h1,h2]
  simp only [mul_add,mul_sub,sub_mul,ha,hcb,hca]
  noncomm_ring

end MaximalNorm

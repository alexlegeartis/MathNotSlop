import Jump
open scoped BigOperators ComplexConjugate
open MeasureTheory Set
namespace Codiff
noncomputable section

def dot {m : ℕ} (t : Fin (m+1)→₀ℝ) (x : RVec m) : ℝ := ∑ k, t k * x k
def phase {m : ℕ} (t : Fin (m+1)→₀ℝ) (x : RVec m) : ℂ := (dot t x:ℂ)*Complex.I

theorem dot_single {m : ℕ} (i : Fin (m+1)) (a : ℝ) (x : RVec m) :
    dot (Finsupp.single i a) x = a*x i := by
  unfold dot
  simp [Finsupp.single_apply, Finset.sum_ite_eq']

theorem dot_sub {m : ℕ} (t u : Fin (m+1)→₀ℝ) (x : RVec m) :
    dot (t-u) x = dot t x-dot u x := by
  simp [dot,sub_mul,Finset.sum_sub_distrib]

theorem dot_neg {m : ℕ} (t : Fin (m+1)→₀ℝ) (x : RVec m) :
    dot (-t) x= -dot t x := by
  simp [dot,neg_mul,Finset.sum_neg_distrib]

theorem phase_single {m : ℕ} (i : Fin (m+1)) (x : RVec m) :
    phase (Finsupp.single i 1) x=(x i:ℂ)*Complex.I := by simp [phase,dot_single]

theorem phase_sub {m : ℕ} (t u : Fin (m+1)→₀ℝ) (x : RVec m) :
    phase (t-u) x = phase t x-phase u x := by simp [phase,dot_sub,sub_mul]

theorem phase_neg {m : ℕ} (t : Fin (m+1)→₀ℝ) (x : RVec m) :
    phase (-t) x = -phase t x := by simp [phase,dot_neg]

def kernel {m : ℕ} (t : Fin (m+1)→₀ℝ) (x : RVec m) : ℂ :=
  Complex.exp (phase t x)-1-(if ‖x‖≤1 then phase t x else 0)

def gaussian {m g : ℕ} (a : Fin g → RVec m) (t : Fin (m+1)→₀ℝ) : ℂ :=
  ((-(∑ j, (dot t (a j))^2)/2 : ℝ):ℂ)

/-- Actual Lévy–Khintchine triplet representation of an arbitrary finite ID
law. The real PSD covariance is written as a real Gram decomposition.
The point zero is excluded; jump kernels are genuinely integrable. -/
def LKRep {m g : ℕ} (G : IDLaw (Fin (m+1))) (b : RVec m)
    (a : Fin g → RVec m) (ν : Measure (RVec m)) : Prop :=
  ν {0}=0 ∧ Integrable levySize ν ∧
  ∀ t, Integrable (kernel t) ν ∧
    G.psi t = phase t b + gaussian a t + ∫ x, kernel t x ∂ν

/-- Classical Lévy–Khintchine existence, not an assumed codifference
identity. HH author manuscript p3, source Sato 1999 Th8.1. -/
def LKPrior : Prop :=
  ∀ m (G : IDLaw (Fin (m+1))), ∃ (g : ℕ) (b : RVec m) (a : Fin g → RVec m)
    (ν : Measure (RVec m)), LKRep G b a ν

theorem kernel_difference {m : ℕ} (i j : Fin (m+1)) (x : RVec m) :
    kernel (Finsupp.single i 1-Finsupp.single j 1) x -
      kernel (Finsupp.single i 1) x - kernel (-Finsupp.single j 1) x =
      jump x i * conj (jump x j) := by
  unfold kernel jump
  simp only [phase_sub,phase_neg,phase_single,map_sub, ←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,map_one]
  rw [Complex.exp_sub, Complex.exp_neg]
  simp only [mul_neg,Complex.exp_neg]
  by_cases hx : ‖x‖≤1 <;> simp only [hx,if_true,if_false, div_eq_mul_inv] <;> ring

theorem gauss_difference {m g : ℕ} (a : Fin g → RVec m) (i j : Fin (m+1)) :
    gaussian a (Finsupp.single i 1-Finsupp.single j 1) -
      gaussian a (Finsupp.single i 1)-gaussian a (-Finsupp.single j 1) =
      ∑ l, ofR (a l) i * conj (ofR (a l) j) := by
  unfold gaussian ofR
  simp only [dot_sub,dot_neg,dot_single,one_mul,neg_sq,Complex.conj_ofReal,Complex.ofReal_sum,
    Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sub]
  have hsum : (∑ l : Fin g, ((a l i:ℂ)-(a l j:ℂ))^2) =
      (∑ l : Fin g, (a l i:ℂ)^2)+(∑ l : Fin g, (a l j:ℂ)^2)-
        2*(∑ l : Fin g, (a l i:ℂ)*(a l j:ℂ)) := by
    calc
      _ = ∑ l : Fin g, ((a l i:ℂ)^2+(a l j:ℂ)^2-2*((a l i:ℂ)*(a l j:ℂ))) :=
        Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [hsum]
  ring

theorem lk_cod {m g : ℕ} {G : IDLaw (Fin (m+1))} {b : RVec m}
    {a : Fin g → RVec m} {ν : Measure (RVec m)} (H : LKRep G b a ν) (i j : Fin (m+1)) :
    cod G i j = (∑ l, ofR (a l) i * conj (ofR (a l) j)) +
      ∫ x, jump x i * conj (jump x j) ∂ν := by
  obtain ⟨_,hν,h⟩ := H
  let A : Fin (m+1)→₀ℝ := Finsupp.single i 1
  let B : Fin (m+1)→₀ℝ := Finsupp.single j 1
  change G.psi (A-B)-G.psi A-G.psi (-B)=_
  rw [(h (A-B)).2,(h A).2,(h (-B)).2,phase_sub,phase_neg]
  have he : (∫ x, kernel (A-B) x ∂ν) - (∫ x, kernel A x ∂ν) -
      (∫ x, kernel (-B) x ∂ν) = ∫ x, jump x i * conj (jump x j) ∂ν := by
    rw [←integral_sub (h (A-B)).1 (h A).1]
    have hi : Integrable (fun x => kernel (A-B) x-kernel A x) ν := (h (A-B)).1.sub (h A).1
    rw [←integral_sub hi (h (-B)).1]
    exact integral_congr_ae (Filter.Eventually.of_forall (kernel_difference i j))
  have hg := gauss_difference a i j
  change gaussian a (A-B)-gaussian a A-gaussian a (-B)=_ at hg
  linear_combination he+hg

end
end Codiff

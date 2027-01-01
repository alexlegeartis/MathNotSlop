import Coeff
open scoped BigOperators ComplexConjugate
open MeasureTheory Set
namespace Codiff
noncomputable section

def poissonExponent {m L : ℕ} (x : Fin L → RVec m) (r : Fin L → ℝ)
    (t : Fin (m+1)→₀ℝ) : ℂ :=
  ∑ l, (r l:ℂ)*(Complex.exp (phase t (x l))-1)

/-- The normalized exponent of a finite independent sum of centered
real Gaussian rank-one vectors and Poisson jump vectors. -/
def FiniteGenerator {m L : ℕ} (G : IDLaw (Fin (m+1))) (a x : Fin L→RVec m)
    (r : Fin L→ℝ) : Prop :=
  (∀ l, 0≤r l) ∧ ∀ t, G.psi t = gaussian a t + poissonExponent x r t

/-- Established finite Gaussian + compound Poisson law existence,
as a special case of the classical Lévy–Khintchine theorem:
arbitrary finite real rank-one vectors, real jump vectors, and nonnegative rates.
This does not assume any codifference identity or finite cone result. -/
def FiniteGenPrior : Prop :=
  ∀ m L (a x : Fin L→RVec m) (r : Fin L→ℝ), (∀ l, 0≤r l) →
    ∃ G : IDLaw (Fin (m+1)), FiniteGenerator G a x r

theorem jump_difference {m : ℕ} (x : RVec m) (i j : Fin (m+1)) :
    (Complex.exp (phase (Finsupp.single i 1-Finsupp.single j 1) x)-1) -
      (Complex.exp (phase (Finsupp.single i 1) x)-1) -
      (Complex.exp (phase (-Finsupp.single j 1) x)-1) = jump x i * conj (jump x j) := by
  simp only [phase_sub,phase_neg,phase_single,jump,map_sub,←Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,map_one,mul_neg,Complex.exp_neg,Complex.exp_sub,div_eq_mul_inv]
  ring

theorem poisson_difference {m L : ℕ} (x : Fin L→RVec m) (r : Fin L→ℝ)
    (i j : Fin (m+1)) :
    poissonExponent x r (Finsupp.single i 1-Finsupp.single j 1) -
      poissonExponent x r (Finsupp.single i 1)-poissonExponent x r (-Finsupp.single j 1) =
    ∑ l, (r l:ℂ)*(jump (x l) i * conj (jump (x l) j)) := by
  unfold poissonExponent
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  rw [←mul_sub,←mul_sub,jump_difference]

theorem finite_gen_cod {m L : ℕ} {G : IDLaw (Fin (m+1))} {a x : Fin L→RVec m}
    {r : Fin L→ℝ} (H : FiniteGenerator G a x r) (i j : Fin (m+1)) :
    cod G i j =
      ∑ l, (ofR (a l) i * conj (ofR (a l) j) +
              (r l:ℂ)*(jump (x l) i*conj (jump (x l) j))) := by
  unfold cod
  rw [H.2,H.2,H.2,Finset.sum_add_distrib]
  linear_combination gauss_difference a i j + poisson_difference x r i j

theorem atom_realize {m : ℕ} {v : Vec m} (hv : RealVec v ∨ Circ v)
    {t : ℝ} (ht : 0≤t) :
    ∃ a x : RVec m, ∃ r : ℝ, 0≤r ∧
      (∀ i j, ofR a i * conj (ofR a j) +
        (r:ℂ)*(jump x i*conj (jump x j)) =
        (t:ℂ)*(v i * conj (v j))) := by
  rcases hv with hr|hc
  · let a : RVec m := fun k => Real.sqrt t*(v k).re
    have H (k) : ofR a k=(Real.sqrt t:ℂ)*v k := by
      have hvk : ((v k).re:ℂ)=v k := by
        apply Complex.ext <;> simp [hr k]
      simp only [ofR,a,Complex.ofReal_mul,hvk]
    refine ⟨a,0,0,by norm_num,?_⟩
    intro i j
    rw [H,H]
    simp only [Complex.ofReal_zero,zero_mul,add_zero,map_mul,Complex.conj_ofReal]
    have he : (Real.sqrt t:ℂ)*(Real.sqrt t:ℂ)=(t:ℂ) := by
      exact_mod_cast Real.mul_self_sqrt ht
    calc
      _ = ((Real.sqrt t:ℂ)*(Real.sqrt t:ℂ))*(v i*conj (v j)) := by ring
      _ = _ := by rw [he]
  · obtain ⟨x,hx⟩ := phase_exists hc
    exact ⟨0,x,t,ht,by intro i j; simp [ofR,hx]⟩

/-- Every finite collection of compatible ray weights gives an actual
Gaussian-plus-finite-compound-Poisson generator with the intended pair codifferences. -/
theorem finite_realization (prior : FiniteGenPrior) {m L : ℕ}
    (t : Fin L→ℝ) (v : Fin L→Vec m) (ht : ∀ l, 0≤t l)
    (hv : ∀ l, RealVec (v l) ∨ Circ (v l)) :
    ∃ (G : IDLaw (Fin (m+1))) (a x : Fin L→RVec m) (r : Fin L→ℝ),
      FiniteGenerator G a x r ∧
      (∀ i j, cod G i j=∑ l, (t l:ℂ)*(v l i*conj (v l j))) := by
  choose a x r hr he using fun l => atom_realize (hv l) (ht l)
  obtain ⟨G,HG⟩ := prior m L a x r hr
  refine ⟨G,a,x,r,HG,?_⟩
  intro i j
  rw [finite_gen_cod HG]
  exact Finset.sum_congr rfl fun l _ => he l i j

theorem lag_finite {m L : ℕ} {P : IDLaw ℤ} {G : IDLaw (Fin (m+1))}
    (HG : MAExp m P G) (t : Fin L→ℝ) (v : Fin L→Vec m)
    (he : ∀ i j, cod G i j=∑ l, (t l:ℂ)*(v l i*conj (v l j))) (h : ℕ) :
    cod P 0 (h:ℤ)=∑ l, (t l:ℂ)*lag (v l) h := by
  rw [ma_lag HG]
  have H (k : Fin (m+1)) :
      (if hh : k.val+h<m+1 then cod G k ⟨k.val+h,hh⟩ else 0)=
        ∑ l, (t l:ℂ)*(if hh : k.val+h<m+1 then v l k*conj (v l ⟨k.val+h,hh⟩) else 0) := by
    by_cases hh : k.val+h<m+1
    · simpa only [dif_pos hh] using he k ⟨k.val+h,hh⟩
    · simp [hh]
  simp_rw [H]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  rw [lag,Finset.mul_sum]

theorem sufficient_coeff (hh : HHPrior) (prior : FiniteGenPrior)
    {m : ℕ} {B : ℝ} {d : Data m} (H : FiniteCone B d) :
    ∃ (P : IDLaw ℤ) (G : IDLaw (Fin (m+1))) (a x : Fin (2*m+1)→RVec m)
      (r : Fin (2*m+1)→ℝ),
      Class m P ∧ MAExp m P G ∧ FiniteGenerator G a x r ∧
      cod P 0 0=(B:ℂ) ∧ processData m P=d ∧
      (∀ h : ℕ, m<h → cod P 0 (h:ℤ)=0) := by
  obtain ⟨t,v,ht,hv,hB,hd⟩ := H
  obtain ⟨G,a,x,r,hG,he⟩ := finite_realization prior t v ht hv
  obtain ⟨P,hP,hMA⟩ := hh.2 m G
  refine ⟨P,G,a,x,r,hP,hMA,hG,?_,?_,fun h h' => tail_zero hMA h'⟩
  · have H0 := lag_finite hMA t v he 0
    simpa only [Nat.cast_zero,lag_zero,hB,Complex.ofReal_sum,Complex.ofReal_mul] using H0
  · ext h
    change cod P 0 ((h.val+1:ℕ):ℤ)=d h
    rw [lag_finite hMA t v he (h.val+1),hd,Finset.sum_apply]
    rfl

end
end Codiff

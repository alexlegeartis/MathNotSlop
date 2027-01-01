import Characterize
import Even
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory Set
namespace Codiff
noncomputable section

instance : Measure.IsOpenPosMeasure haarCircle := by
  unfold haarCircle
  exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_lt_top _ _).ne)

theorem density_eq {p q : Circle→ℝ} (hp : Continuous p) (hq : Continuous q)
    (hnp : ∀ z, 0≤p z) (hnq : ∀ z, 0≤q z)
    (H : spectral haarCircle p=spectral haarCircle q) : p=q := by
  have he := (withDensity_eq_iff_of_sigmaFinite
    (μ:=haarCircle) hp.measurable.ennreal_ofReal.aemeasurable
    hq.measurable.ennreal_ofReal.aemeasurable).mp H
  exact Measure.eq_of_ae_eq (he.mono fun z hz => (ENNReal.ofReal_eq_ofReal_iff (hnp z) (hnq z)).mp hz) hp hq

theorem finite_density_even {m L : ℕ} {t : Fin L→ℝ} {v : Fin L→Vec m}
    (ht : ∀ l, 0≤t l) (hv : ∀ l, RealVec (v l) ∨ Circ (v l))
    (h0 : density t v 1=0) :
    ∀ z : Circle, density t v z⁻¹=density t v z := by
  intro z
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg
    (f:=fun l => t l*sqpoly (v l) (1:ℂ)) (fun l _ => mul_nonneg (ht l) (sqpoly_nonneg _ _))).mp
      (show (∑ l, t l * sqpoly (v l) (1:ℂ))=0 from by simpa [density] using h0)
  unfold density
  rw [Circle.coe_inv_eq_conj]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases hz : t l=0
  · simp [hz]
  · rcases hv l with hr|hc
    · rw [real_even _ hr]
    · have hpol : sqpoly (v l) 1=0 := Or.resolve_left (mul_eq_zero.mp (hterms l hl)) hz
      have hzero := circ_at_one _ hc hpol
      simp [hzero,sqpoly,poly]

/-- Every continuous trigonometric-polynomial version of an admissible
density that vanishes at 1 is even; uniqueness of continuous densities via
full support makes this stronger than a statement about one representation. -/
theorem admissible_zero_even (hh : HHPrior) (lk : LKPrior)
    (gen : FiniteGenPrior) (uq : FourierUnique) {m : ℕ}
    {p : Circle→ℝ} (hp : Continuous p) (hn : ∀ z,0≤p z)
    (H : Occurs m (spectral haarCircle p)) (h0 : p 1=0) :
      ∀ z : Circle, p z⁻¹=p z := by
  letI : IsFiniteMeasure (spectral haarCircle p) := isFiniteMeasure_withDensity_ofReal
    (((hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      : Integrable p haarCircle).hasFiniteIntegral)
  obtain ⟨t,v,ht,hv,he⟩ := (harrelson_houdre hh lk gen uq m _).mp H
  have e := density_eq hp (cont_density t v) hn (density_nonneg ht) he
  rw [e] at h0 ⊢
  exact finite_density_even ht hv h0

/-- Literal real trigonometric polynomial of degree at most m. The
matrix of coefficients here is just an ungrouped Laurent representation:
every exponent i-j lies in [-m,m], and every such exponent occurs. -/
def Trig (m : ℕ) (p : Circle→ℝ) : Prop :=
  ∃ A : Fin (m+1)→Fin (m+1)→ℂ, ∀ z : Circle,
    (p z:ℂ)=∑ i,∑ j, A i j*(z:ℂ)^((i.val:ℤ)-j.val)

theorem trig_square {m : ℕ} (u : Vec m) :
    Trig m (fun z : Circle => sqpoly u (z:ℂ)) := by
  refine ⟨fun i j => u i*conj (u j),?_⟩
  intro z
  exact expand_sqpoly u (z:ℂ) (Circle.normSq_coe z)

/-- Classical real Fejér–Riesz factorization: an even nonnegative
real Laurent polynomial of degree ≤m admits a real spectral factor
of degree ≤m. HH 2003 §2 Proposition2.1/2.2 uses this Gaussian case;
see Dimitrov, Extremal Positive Trigonometric Polynomials (2002),
p5 Theorem 4 (nonnegative cosine polynomials), and Bin Han, 2024
lecture, PDF p124, real-coefficient Fejér–Riesz lemma. -/
def RealFRPrior : Prop :=
  ∀ m (p : Circle→ℝ), Trig m p → (∀ z,0≤p z) →
    (∀ z, p z⁻¹=p z) →
      ∃ u : Vec m, RealVec u ∧ ∀ z : Circle, p z = sqpoly u (z:ℂ)

theorem even_nonnegative (hh : HHPrior) (lk : LKPrior) (gen : FiniteGenPrior)
    (uq : FourierUnique) (fr : RealFRPrior) {m : ℕ} {p : Circle→ℝ}
    (h : Trig m p) (hn : ∀ z,0≤p z) (he : ∀ z,p z⁻¹=p z) :
      Occurs m (spectral haarCircle p) := by
  obtain ⟨u,hu,hs⟩ := fr m p h hn he
  let t : Fin (2*m+1)→ℝ := fun l => if l=0 then 1 else 0
  let v : Fin (2*m+1)→Vec m := fun _ => u
  have ht (l) : 0≤t l := by dsimp [t]; split_ifs <;> norm_num
  have hd : p=density t v := by
    funext z
    rw [hs z]
    unfold density t v
    rw [Finset.sum_eq_single (0:Fin (2*m+1))]
    · simp
    · intro l hl hl0; simp [hl0]
    · simp
  rw [hd]
  letI : IsFiniteMeasure (spectral haarCircle (density t v)) := finite_density t v
  exact (harrelson_houdre hh lk gen uq m _).mpr ⟨t,v,ht,fun _ => Or.inl hu,rfl⟩

def oneCoef {m : ℕ} (i : Fin (m+1)) (a : ℂ) : Vec m := fun k => if k=i then a else 0

theorem poly_oneCoef {m : ℕ} (i : Fin (m+1)) (a z : ℂ) :
    poly (oneCoef i a) z = a*z^i.val := by
  unfold poly oneCoef
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji; simp [hji]
  · simp

theorem poly_add {m : ℕ} (u v : Vec m) (z : ℂ) :
    poly (u+v) z=poly u z+poly v z := by
  simp [poly,Pi.add_apply,add_mul,Finset.sum_add_distrib]

def starP (z : Circle) : ℝ := Complex.normSq (((z:ℂ)-1)*((z:ℂ)-Complex.I))

theorem star_cont : Continuous starP := by
  unfold starP
  exact Complex.continuous_normSq.comp
    ((circle_cont_coe.sub continuous_const).mul (circle_cont_coe.sub continuous_const))

theorem star_nonneg (z : Circle) : 0≤starP z := Complex.normSq_nonneg _

theorem star_trig {m : ℕ} (hm : 2≤m) : Trig m starP := by
  let i1 : Fin (m+1) := ⟨1,by omega⟩
  let i2 : Fin (m+1) := ⟨2,by omega⟩
  let u := oneCoef (0:Fin (m+1)) Complex.I + oneCoef i1 (-(1+Complex.I)) +
    oneCoef i2 1
  have he : starP=fun z : Circle => sqpoly u (z:ℂ) := by
    funext z
    unfold starP sqpoly u
    rw [poly_add,poly_add,poly_oneCoef,poly_oneCoef,poly_oneCoef]
    congr 1
    simp [i1,i2]
    ring
  rw [he]; exact trig_square u

def iCircle : Circle := ⟨Complex.I,by simp [Submonoid.unitSphere]⟩

theorem star_one : starP 1=0 := by simp [starP]
theorem star_I : starP iCircle=0 := by simp [starP,iCircle]
theorem star_negI : starP iCircle⁻¹=8 := by
  rw [starP,Circle.coe_inv_eq_conj]
  change Complex.normSq ((conj Complex.I-1)*(conj Complex.I-Complex.I))=8
  rw [Complex.conj_I,Complex.normSq_mul]
  norm_num [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]

theorem excluded_density (hh : HHPrior) (lk : LKPrior)
    (gen : FiniteGenPrior) (uq : FourierUnique) (m : ℕ) (hm : 2≤m) :
    Trig m starP ∧ (∀ z, 0≤starP z) ∧ ¬ Occurs m (spectral haarCircle starP) := by
  refine ⟨star_trig hm,star_nonneg,?_⟩
  intro H
  have e := admissible_zero_even hh lk gen uq star_cont star_nonneg H star_one iCircle
  rw [star_I,star_negI] at e
  norm_num at e

end
end Codiff

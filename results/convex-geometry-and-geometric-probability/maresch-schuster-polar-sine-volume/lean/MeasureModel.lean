import Euclid
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntegrableOn
open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory Set Metric
namespace MS
noncomputable section

abbrev U (n : ℕ) := ↥(Metric.sphere (0:E n) 1)
lemma unit_norm {n : ℕ} (u : U n) : ‖(u:E n)‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using u.property

def axisUnit {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n)) (i : Fin n) : U n := ⟨b i,by simp [Metric.mem_sphere,dist_zero_right,b.norm_eq_one]⟩
def negUnit {n : ℕ} (u : U n) : U n := ⟨-(u:E n),by simp [Metric.mem_sphere,dist_zero_right,unit_norm]⟩
lemma negUnit_neg {n : ℕ} (u : U n) : negUnit (negUnit u)=u := by ext; simp [negUnit]
lemma negUnit_continuous (n : ℕ) : Continuous (negUnit (n:=n)) := by
  apply Continuous.subtype_mk; exact continuous_subtype_val.neg

def EvenMeasure {n : ℕ} (μ : Measure (U n)) : Prop := Measure.map negUnit μ=μ
def IsoMeasure {n : ℕ} (μ : Measure (U n)) : Prop := ∀ x : E n, (∫ u, (inner ℝ x (u:E n))^2 ∂μ)=‖x‖^2

def aPower {n : ℕ} (μ : Measure (U n)) (j : ℕ) (x : E n) : ℝ := ∫ u, (inner ℝ x (u:E n))^(2*j) ∂μ
def basisPower {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n)) (j : ℕ) (x : E n) : ℝ := ∑ i,(inner ℝ x (b i))^(2*j)

def IsCross {n : ℕ} (μ : Measure (U n)) : Prop := ∃ b : OrthonormalBasis (Fin n) ℝ (E n),
    ∀ u∈μ.support,∃ i : Fin n, u=axisUnit b i ∨ u=negUnit (axisUnit b i)

lemma unit_inner_abs {n : ℕ} (x u : U n) : |inner ℝ (x:E n) (u:E n)|≤1 := by
  simpa [unit_norm] using abs_real_inner_le_norm (x:E n) (u:E n)
lemma pow_inner_integrable {n : ℕ} (μ : Measure (U n)) [IsFiniteMeasure μ] (x : E n) (k : ℕ) :
    Integrable (fun u : U n => (inner ℝ x (u:E n))^k) μ := by
  apply Integrable.of_bound (C:=‖x‖^k)
  · exact (continuous_const.inner continuous_subtype_val |>.pow k).aestronglyMeasurable
  · apply ae_of_all; intro u
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [unit_norm] using abs_real_inner_le_norm x (u:E n)) _
lemma aPower_nonneg {n : ℕ} (μ : Measure (U n)) (j : ℕ) (x : E n) : 0≤aPower μ j x := by
  apply integral_nonneg; intro u; change 0 ≤ (inner ℝ x (u:E n))^(2*j); rw [pow_mul]; positivity
lemma aPower_le_one {n : ℕ} (μ : Measure (U n)) [IsFiniteMeasure μ] (hi : IsoMeasure μ) {j : ℕ} (hj : 0<j) (x : U n) : aPower μ j (x:E n)≤1 := by
  have he := hi (x:E n); rw [unit_norm,one_pow] at he
  apply le_trans _ he.le
  apply integral_mono (pow_inner_integrable μ _ _) (pow_inner_integrable μ _ _)
  intro u
  change (inner ℝ (x:E n) (u:E n))^(2*j) ≤ (inner ℝ (x:E n) (u:E n))^2
  have h : (inner ℝ (x:E n) (u:E n))^2≤1 := by nlinarith [unit_inner_abs x u,sq_abs (inner ℝ (x:E n) (u:E n)),abs_nonneg (inner ℝ (x:E n) (u:E n))]
  rw [pow_mul]
  simpa only [pow_one] using pow_le_pow_of_le_one (sq_nonneg _) h hj

structure Cubature {n : ℕ} (μ : Measure (U n)) (d : ℕ) where
  m : ℕ
  w : Fin m→ℝ
  u : Fin m→U n
  nonneg : ∀ s,0≤w s
  supported : ∀ s,u s∈μ.support
  exactMom : ∀ (x : E n) (k : ℕ), k≤d → (∫ y,(inner ℝ x (y:E n))^k ∂μ)=∑ s,w s*(inner ℝ x (u s:E n))^k
/-- Tchakaloff's theorem, restricted to directional polynomial powers of degree at
    most d on the compact Euclidean sphere. Finite measure and support only. -/
def CubatureInput : Prop := ∀ (n : ℕ) (μ : Measure (U n)) [IsFiniteMeasure μ] (d : ℕ), Nonempty (Cubature μ d)

lemma Cubature.iso {n d : ℕ} {μ : Measure (U n)} (C : Cubature μ d) (hd : 2≤d) (hi : IsoMeasure μ) :
    FiniteIso C.w (fun s=>(C.u s:E n)) := by
  intro x; rw [←C.exactMom x 2 hd]; exact hi x
lemma Cubature.mass {n d : ℕ} {μ : Measure (U n)} [IsFiniteMeasure μ] (C : Cubature μ d) (hd : 2≤d) (hi : IsoMeasure μ) :
    μ.real univ=(n:ℝ) := by
  have hm := iso_mass (fun s=>unit_norm (C.u s)) (C.iso hd hi)
  have he := C.exactMom (0:E n) 0 (Nat.zero_le d)
  simp [integral_const] at he
  exact he.trans hm
lemma Cubature.nonempty {n d : ℕ} {μ : Measure (U n)} (C : Cubature μ d) (hd : 2≤d) (hi : IsoMeasure μ) (hn : 0<n) :
    Nonempty (Fin C.m) := by
  have hm := iso_mass (fun s=>unit_norm (C.u s)) (C.iso hd hi)
  by_contra! h
  letI : IsEmpty (Fin C.m) := h
  have hzero : (∑ s,C.w s)=0 := by simp
  rw [hzero] at hm
  exact (ne_of_gt (show 0<(n:ℝ) by exact_mod_cast hn)) hm.symm
lemma aPower_continuous (prior : CubatureInput) {n : ℕ} (μ : Measure (U n)) [IsFiniteMeasure μ] (j : ℕ) :
    Continuous (aPower μ j) := by
  obtain ⟨C⟩ := prior n μ (2*j)
  have he : aPower μ j = fun x=>∑ s,C.w s*(inner ℝ x (C.u s:E n))^(2*j) := funext fun x=>C.exactMom x (2*j) le_rfl
  rw [he]
  exact continuous_finset_sum _ (fun s _=>continuous_const.mul ((continuous_id.inner continuous_const).pow _))
lemma basisPower_continuous {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n)) (j : ℕ) : Continuous (basisPower b j) := by
  unfold basisPower; exact continuous_finset_sum _ (fun s _=>(continuous_id.inner continuous_const).pow _)
lemma basisPower_nonneg {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n)) (j : ℕ) (x : E n) : 0≤basisPower b j x := by
  apply Finset.sum_nonneg; intro i hi; rw [pow_mul]; positivity
lemma basisPower_le_one {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n)) {j : ℕ} (hj : 0<j) (x : U n) : basisPower b j (x:E n)≤1 := by
  have he := b.sum_sq_inner_left (x:E n); rw [unit_norm,one_pow] at he
  apply le_trans _ he.le
  apply Finset.sum_le_sum; intro i hi
  have hb : |inner ℝ (x:E n) (b i)|≤1 := by simpa [unit_norm,b.norm_eq_one] using abs_real_inner_le_norm (x:E n) (b i)
  rw [pow_mul]
  have hs : (inner ℝ (x:E n) (b i))^2≤1 := by nlinarith [sq_abs (inner ℝ (x:E n) (b i)),abs_nonneg (inner ℝ (x:E n) (b i))]
  simpa only [pow_one] using pow_le_pow_of_le_one (sq_nonneg _) hs hj

end
end MS

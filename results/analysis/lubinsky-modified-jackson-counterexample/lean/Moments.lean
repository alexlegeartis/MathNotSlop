import Support
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate
open scoped BigOperators Polynomial Topology Matrix
open Filter Set MeasureTheory Polynomial Matrix
namespace Jackson
noncomputable section

def weight (W : ℝ → ℝ) (j : ℕ) (e x : ℝ) : ℝ := W x*factor j e x

def moment (U g : ℝ → ℝ) (k : ℕ) : ℝ := ∫ x, (x^2)^k*g x*U x^2

def mat (W : ℝ → ℝ) (j : ℕ) (e : ℝ) : Matrix (Fin (j+1)) (Fin (j+1)) ℝ :=
  fun k i => moment (weight W j e) (χ j i) k.val
def rhs (W : ℝ → ℝ) (j : ℕ) (e : ℝ) : Fin (j+1) → ℝ :=
  fun k => -moment (weight W j e) (χ₀ j) k.val
def aa (W : ℝ → ℝ) (j : ℕ) (e : ℝ) : ℝ := (mat W j e).det
def cc (W : ℝ → ℝ) (j : ℕ) (e : ℝ) : Fin (j+1) → ℝ :=
  Matrix.cramer (mat W j e) (rhs W j e)

theorem weight_cont {W : ℝ → ℝ} (hW : Continuous W) (j : ℕ) (e : ℝ) :
    Continuous (weight W j e) := hW.mul (factor_smooth j e).continuous

theorem compact_mul_integrable {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hs : HasCompactSupport g) : Integrable (fun x => g x*h x) :=
  (hg.mul hh).integrable_of_hasCompactSupport hs.mul_right

theorem moment_integrable {U g : ℝ → ℝ} (hU : Continuous U) (hg : Continuous g)
    (hs : HasCompactSupport g) (k : ℕ) :
    Integrable (fun x : ℝ => (x^2)^k*g x*U x^2) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (((continuous_id.pow 2).pow k).mul hg).mul (hU.pow 2)
  · exact (hs.mul_left (f:=fun x : ℝ => (x^2)^k)).mul_right

theorem poly_moment_integrable {U g : ℝ → ℝ} (hU : Continuous U) (hg : Continuous g)
    (hs : HasCompactSupport g) (p : ℝ[X]) :
    Integrable (fun x : ℝ => p.eval (x^2)*g x*U x^2) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact ((p.continuous.comp (continuous_id.pow 2)).mul hg).mul (hU.pow 2)
  · exact (hs.mul_left (f:=fun x : ℝ => p.eval (x^2))).mul_right

theorem moment_poly_linearity {U g : ℝ → ℝ} (hU : Continuous U) (hg : Continuous g)
    (hs : HasCompactSupport g) {m : ℕ} (a : Fin m → ℝ) :
    ∫ x : ℝ, (∑ k, a k*(x^2)^k.val)*g x*U x^2 =
      ∑ k, a k * moment U g k.val := by
  calc
    _ = ∫ x : ℝ, ∑ k, a k*((x^2)^k.val*g x*U x^2) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ k, ∫ x : ℝ, a k*((x^2)^k.val*g x*U x^2) := by
      exact integral_finsetSum _ (fun k _ => (moment_integrable hU hg hs k.val).const_mul (a k))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_const_mul]
      rfl

theorem root_from_zero_mean {W : ℝ → ℝ} (hW : Continuous W)
    (hpos : ∀ x, 0<W x) (j : ℕ) (i : Fin (j+1)) (p : ℝ[X])
    (hzero : ∫ x : ℝ, p.eval (x^2)*χ j i x*(weight W j 0 x)^2=0) :
    ∃ t ∈ Icc (A j i) (A j i+3), p.eval t=0 := by
  classical
  by_contra hn
  push Not at hn
  let a := A j i
  have hno : ∀ t ∈ Icc a (a+3), p.eval t≠0 := hn
  have ha : a ∈ Icc a (a+3) := ⟨le_rfl,by linarith⟩
  let t₀ := a+3/2
  have ht₀ : t₀∈Icc a (a+3) := by dsimp [t₀]; constructor <;> linarith
  have htpos : 0≤t₀ := by dsimp [t₀,a]; linarith [A_ge j i,B_pos j]
  let x₀ := Real.sqrt t₀
  have hx₀ : x₀^2=t₀ := Real.sq_sqrt htpos
  have hχ : χ j i x₀=1 := by
    apply bump_one <;> rw [hx₀] <;> dsimp [t₀,a] <;> linarith
  have hp0 : 0<weight W j 0 x₀ := by
    apply mul_pos (hpos _)
    apply factor_plateau_pos i <;> rw [hx₀] <;> dsimp [t₀,a] <;> linarith
  let f : ℝ → ℝ := fun x => p.eval (x^2)*χ j i x*(weight W j 0 x)^2
  have hfcont : Continuous f := ((p.continuous.comp (continuous_id.pow 2)).mul (χ_smooth j i).continuous).mul
    ((weight_cont hW j 0).pow 2)
  have hfint : Integrable f := poly_moment_integrable (weight_cont hW j 0) (χ_smooth j i).continuous (χ_compact j i) p
  have hfx : f x₀≠0 := by
    dsimp [f]
    rw [hx₀,hχ,mul_one]
    exact mul_ne_zero (hno t₀ ht₀) (pow_ne_zero _ hp0.ne')
  have hsupport (x : ℝ) (hx : χ j i x≠0) : x^2∈Icc a (a+3) := by
    refine ⟨?_,?_⟩
    · by_contra hh; push Not at hh; exact hx (bump_zero_left hh.le)
    · by_contra hh; push Not at hh; exact hx (bump_zero_right hh.le)
  rcases lt_or_gt_of_ne (hno a ha) with han | hap
  · have hneg (t : ℝ) (ht : t∈Icc a (a+3)) : p.eval t<0 := by
      by_contra ht'
      push Not at ht'
      have hz : (0:ℝ) ∈ Icc (p.eval a) (p.eval t) := ⟨han.le,ht'⟩
      obtain ⟨z,hz,hval⟩ := isPreconnected_Icc.intermediate_value ha ht p.continuous.continuousOn hz
      exact hno z hz hval
    have hnon : 0≤(-f) := by
      intro x
      change 0≤-(p.eval (x^2)*χ j i x*(weight W j 0 x)^2)
      by_cases hx : χ j i x=0
      · simp [hx]
      · have hh := hneg (x^2) (hsupport x hx)
        nlinarith [mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hh.le (χ_bounds j i x).1) (sq_nonneg (weight W j 0 x))]
    have hnegint := integral_pos_of_integrable_nonneg_nonzero hfcont.neg hfint.neg hnon
      (show (-f) x₀≠0 by simpa using hfx)
    change 0 < ∫ x, -(f x) at hnegint
    rw [integral_neg] at hnegint
    change 0 < -(∫ x, p.eval (x^2)*χ j i x*(weight W j 0 x)^2) at hnegint
    linarith
  · have hpos' (t : ℝ) (ht : t∈Icc a (a+3)) : 0<p.eval t := by
      by_contra ht'
      push Not at ht'
      have hz : (0:ℝ) ∈ Icc (p.eval t) (p.eval a) := ⟨ht',hap.le⟩
      obtain ⟨z,hz,hval⟩ := isPreconnected_Icc.intermediate_value ht ha p.continuous.continuousOn hz
      exact hno z hz hval
    have hnon : 0≤f := by
      intro x
      change 0≤p.eval (x^2)*χ j i x*(weight W j 0 x)^2
      by_cases hx : χ j i x=0
      · simp [hx]
      · exact mul_nonneg (mul_nonneg (hpos' _ (hsupport x hx)).le (χ_bounds j i x).1) (sq_nonneg _)
    have hposint := integral_pos_of_integrable_nonneg_nonzero hfcont hfint hnon hfx
    exact (ne_of_gt hposint) hzero

def polynomialOf {m : ℕ} (z : Fin m → ℝ) : ℝ[X] :=
  ∑ k, Polynomial.monomial k.val (z k)

theorem polynomialOf_eval {m : ℕ} (z : Fin m → ℝ) (t : ℝ) :
    (polynomialOf z).eval t=∑ k,z k*t^k.val := by
  simp [polynomialOf,Polynomial.eval_finsetSum]
theorem polynomialOf_coeff {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    (polynomialOf z).coeff i.val=z i := by
  unfold polynomialOf
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    have hh : k.val≠i.val := fun h => hki (Fin.ext h)
    simp [Polynomial.coeff_monomial,hh]
  · simp
theorem polynomialOf_ne_zero {m : ℕ} (z : Fin m → ℝ) (hz : z≠0) : polynomialOf z≠0 := by
  intro h
  apply hz
  funext i
  rw [← polynomialOf_coeff z i,h]
  simp
theorem polynomialOf_degree (j : ℕ) (z : Fin (j+1) → ℝ) : (polynomialOf z).natDegree≤j := by
  unfold polynomialOf
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (by omega)

theorem mat_det_nonzero {W : ℝ → ℝ} (hW : Continuous W) (hpos : ∀ x, 0<W x) (j : ℕ) :
    (mat W j 0).det≠0 := by
  intro h
  obtain ⟨z,hz,hker⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  let p := polynomialOf z
  have hp : p≠0 := polynomialOf_ne_zero z hz
  have hzero (i : Fin (j+1)) : ∫ x : ℝ, p.eval (x^2)*χ j i x*(weight W j 0 x)^2=0 := by
    simp_rw [p,polynomialOf_eval]
    rw [moment_poly_linearity (weight_cont hW j 0) (χ_smooth j i).continuous (χ_compact j i)]
    have hh := congrFun hker i
    simpa [Matrix.vecMul,dotProduct,mat] using hh
  have he (i : Fin (j+1)) := root_from_zero_mean hW hpos j i p (hzero i)
  choose t ht hz' using he
  have hinj : Function.Injective t := by
    intro i k hh
    rcases lt_trichotomy i k with hl | rfl | hl
    · have hsep := separated i k hl
      have hi := (ht i).2
      have hk := (ht k).1
      rw [hh] at hi
      linarith
    · rfl
    · have hsep := separated k i hl
      have hi := (ht i).1
      have hk := (ht k).2
      rw [hh] at hi
      linarith
  let T := Finset.univ.image t
  have hT : T.card=j+1 := by simp [T,Finset.card_image_of_injective _ hinj]
  have hsubset : T ⊆ p.roots.toFinset := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hz' i))
  have hcard := Finset.card_le_card hsubset
  have hc := Multiset.toFinset_card_le p.roots
  have hd := Polynomial.card_roots' p
  have hpd : p.natDegree≤j := polynomialOf_degree j z
  omega

theorem witness_moment_zero {W : ℝ → ℝ} (hW : Continuous W) (j : ℕ) (e : ℝ)
    (k : Fin (j+1)) :
    moment (weight W j e) (witness j (aa W j e) (cc W j e)) k.val=0 := by
  have hU := weight_cont hW j e
  have h0 := moment_integrable hU (χ₀_smooth j).continuous (χ₀_compact j) k.val
  have hi (i : Fin (j+1)) := moment_integrable hU (χ_smooth j i).continuous (χ_compact j i) k.val
  let U := weight W j e
  let a := aa W j e
  let c := cc W j e
  change (∫ x : ℝ, (x^2)^k.val*(a*χ₀ j x+∑ i,c i*χ j i x)*U x^2)=0
  have heq : (fun x : ℝ => (x^2)^k.val*(a*χ₀ j x+∑ i,c i*χ j i x)*U x^2) =
      fun x => a*((x^2)^k.val*χ₀ j x*U x^2)+∑ i,c i*((x^2)^k.val*χ j i x*U x^2) := by
    funext x
    simp only [mul_add,Finset.mul_sum,add_mul,Finset.sum_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro i _; ring
  rw [heq,integral_add (h0.const_mul _) (integrable_finsetSum _ (fun i _ => (hi i).const_mul _)),
    integral_const_mul,integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  simp_rw [integral_const_mul]
  have hm := congrFun (Matrix.mulVec_cramer (mat W j e) (rhs W j e)) k
  change (∑ i, mat W j e k i*cc W j e i)=aa W j e*rhs W j e k at hm
  have hswap : (∑ i, c i*(∫ x : ℝ, (x^2)^k.val*χ j i x*U x^2))=
      ∑ i,mat W j e k i*cc W j e i := by
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [hswap,hm]
  change aa W j e*moment U (χ₀ j) k.val+aa W j e*(-moment U (χ₀ j) k.val)=0
  ring

end
end Jackson

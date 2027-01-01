import SeriesTransfer
open scoped BigOperators ENNReal RealInnerProductSpace
open MeasureTheory Set Finset
namespace MS
noncomputable section

/-- Sine-transform support function and the corresponding cross measure gauge. -/
def sineGauge {n : ℕ} (μ : Measure (U n)) (y : E n) : ℝ :=
    ∫ u, Real.sqrt (‖y‖^2-(inner ℝ y (u:E n))^2) ∂μ
def basisGauge {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n)) (y : E n) : ℝ :=
    ∑ i,Real.sqrt (‖y‖^2-(inner ℝ y (b i))^2)
def AF {n : ℕ} (μ : Measure (U n)) (k : ℕ) (x : U n) := aPower μ (k+1) (x:E n)
def BF {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n)) (k : ℕ) (x : U n) := basisPower b (k+1) (x:E n)

lemma AF_zero {n} (μ : Measure (U n)) (k : ℕ) (x : U n) : 0≤AF μ k x := aPower_nonneg μ _ _
lemma AF_one {n} (μ : Measure (U n)) [IsFiniteMeasure μ] (hi : IsoMeasure μ) (k : ℕ) (x : U n) : AF μ k x≤1 :=
    aPower_le_one μ hi (by omega) x
lemma AF_cont {n} (cub : CubatureInput) (μ : Measure (U n)) [IsFiniteMeasure μ] (k : ℕ) : Continuous (AF μ k) :=
    (aPower_continuous cub μ _).comp continuous_subtype_val
lemma BF_zero {n} (b : OrthonormalBasis (Fin n) ℝ (E n)) (k : ℕ) (x : U n) : 0≤BF b k x := basisPower_nonneg b _ _
lemma BF_one {n} (b : OrthonormalBasis (Fin n) ℝ (E n)) (k : ℕ) (x : U n) : BF b k x≤1 :=
    basisPower_le_one b (by omega) x
lemma BF_cont {n} (b : OrthonormalBasis (Fin n) ℝ (E n)) (k : ℕ) : Continuous (BF b k) :=
    (basisPower_continuous b _).comp continuous_subtype_val

lemma sine_hom_aux {n} (x u : E n) (t : ℝ) (ht : 0≤t) :
    Real.sqrt (‖t•x‖^2-(inner ℝ (t•x) u)^2) =
      t*Real.sqrt (‖x‖^2-(inner ℝ x u)^2) := by
  rw [norm_smul,Real.norm_of_nonneg ht,real_inner_smul_left]
  rw [show (t*‖x‖)^2-(t*inner ℝ x u)^2=t^2*(‖x‖^2-(inner ℝ x u)^2) by ring]
  rw [Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht]
lemma sine_hom {n} (μ : Measure (U n)) (t : ℝ) (ht : 0≤t) (x : E n) :
    sineGauge μ (t•x)=t*sineGauge μ x := by
  simp only [sineGauge,sine_hom_aux _ _ _ ht,integral_const_mul]
lemma basis_hom {n} (b : OrthonormalBasis (Fin n) ℝ (E n)) (t : ℝ) (ht : 0≤t) (x : E n) :
    basisGauge b (t•x)=t*basisGauge b x := by
  simp only [basisGauge,sine_hom_aux _ _ _ ht,mul_sum]

lemma square_unit {n} (x u : U n) : (inner ℝ (x:E n) (u:E n))^2≤1 := by
  nlinarith [unit_inner_abs x u,sq_abs (inner ℝ (x:E n) (u:E n)),abs_nonneg (inner ℝ (x:E n) (u:E n))]
lemma sqrt_sum {n} (B : SqrtSeries) (x u : U n) :
    1-Real.sqrt (1-(inner ℝ (x:E n) (u:E n))^2) =
       ∑' k,B.b k*(inner ℝ (x:E n) (u:E n))^(2*(k+1)) := by
  simpa only [pow_mul] using B.formula _ (sq_nonneg _) (square_unit x u)
lemma term_bound {n} (B : SqrtSeries) (x u : U n) (k : ℕ) :
    ‖B.b k*(inner ℝ (x:E n) (u:E n))^(2*(k+1))‖≤B.b k := by
  rw [pow_mul,Real.norm_of_nonneg (mul_nonneg (B.pos k).le (pow_nonneg (sq_nonneg _) _))]
  exact mul_le_of_le_one_right (B.pos k).le (pow_le_one₀ (sq_nonneg _) (square_unit x u))

theorem sine_sphere {n} (cub : CubatureInput) (B : SqrtSeries) (μ : Measure (U n)) [IsFiniteMeasure μ] (hi : IsoMeasure μ) (x : U n) :
    sineGauge μ (x:E n)=(n:ℝ)-total B (AF μ) x := by
  let f (k : ℕ) (u : U n) := B.b k*(inner ℝ (x:E n) (u:E n))^(2*(k+1))
  have hf (k : ℕ) : Integrable (f k) μ := (pow_inner_integrable μ _ _).const_mul _
  have hs : Summable (fun k=>∫ u,‖f k u‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun k=>integral_nonneg (fun _=>norm_nonneg _)) ?_ (B.sum_one.summable.mul_left (μ.real univ))
    intro k
    have H := integral_mono (hf k).norm (integrable_const (B.b k)) (fun u=>term_bound B x u k)
    simpa [integral_const,mul_comm] using H
  have H := integral_tsum_of_summable_integral_norm hf hs
  have he (k : ℕ) : (∫ u,f k u ∂μ)=B.b k*AF μ k x := by simp [f,AF,aPower,integral_const_mul]
  simp_rw [he] at H
  have hpt : (fun u=>∑' k,f k u)=fun u : U n=>1-Real.sqrt (1-(inner ℝ (x:E n) (u:E n))^2) := funext fun u=>(sqrt_sum B x u).symm
  rw [hpt] at H
  have hi' : Integrable (fun u : U n=>Real.sqrt (1-(inner ℝ (x:E n) (u:E n))^2)) μ := by
    apply Integrable.of_bound (C:=1)
    · exact (continuous_const.sub ((continuous_const.inner continuous_subtype_val).pow 2) |>.sqrt).aestronglyMeasurable
    · apply ae_of_all; intro u
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      apply (Real.sqrt_le_sqrt (show 1-(inner ℝ (x:E n) (u:E n))^2≤1 by nlinarith)).trans
      norm_num
  rw [integral_sub (integrable_const _) hi'] at H
  obtain ⟨C⟩ := cub n μ 2
  rw [integral_const,smul_eq_mul,mul_one,C.mass le_rfl hi] at H
  unfold sineGauge
  simp only [unit_norm,one_pow]
  unfold total
  linarith

theorem basis_sphere {n} (B : SqrtSeries) (b : OrthonormalBasis (Fin n) ℝ (E n)) (x : U n) :
    basisGauge b (x:E n)=(n:ℝ)-total B (BF b) x := by
  have hs (i : Fin n) : Summable (fun k=>B.b k*(inner ℝ (x:E n) (b i))^(2*(k+1))) := by
    refine Summable.of_nonneg_of_le (fun k=>mul_nonneg (B.pos k).le ?_) (fun k=>?_) B.sum_one.summable
    · rw [pow_mul]; positivity
    · exact (le_abs_self _).trans (show ‖B.b k*(inner ℝ (x:E n) (b i))^(2*(k+1))‖≤B.b k from term_bound B x (axisUnit b i) k)
  have he (i : Fin n) := sqrt_sum B x (axisUnit b i)
  have hsum : (∑ i, (1-Real.sqrt (1-(inner ℝ (x:E n) (b i))^2)))=total B (BF b) x := by
    simp_rw [show ∀ i : Fin n,1-Real.sqrt (1-(inner ℝ (x:E n) (b i))^2)=∑' k,B.b k*(inner ℝ (x:E n) (b i))^(2*(k+1)) from he]
    unfold total BF basisPower
    simp_rw [mul_sum]
    rw [Summable.tsum_finsetSum (fun i _=>hs i)]
  unfold basisGauge
  rw [sum_sub_distrib] at hsum
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  simp only [unit_norm,one_pow]
  linarith

end
end MS

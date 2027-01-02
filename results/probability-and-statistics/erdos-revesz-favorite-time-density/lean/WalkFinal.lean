import Mathlib.Tactic.Ring
import PathCover
import Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import EntranceFinal


/-! Consolidated from Elapsed.lean; unreplayed downstream module. -/
open MeasureTheory Set Finset
namespace ER

def history (t : ℕ) (E : Set Path) : Prop :=
  ∀ f g : Path, (∀ i ≤ t, f i = g i) → (f ∈ E ↔ g ∈ E)

lemma occ_agree {f g : Path} {n : ℕ} (H : ∀ i < n, f i = g i) (x : ℤ) :
    occ f n x = occ g n x := by
  unfold occ
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  by_cases hi : i < n
  · simp [hi,H i hi]
  · simp [hi]

lemma height_agree {f g : Path} {n : ℕ} (H : ∀ i < n, f i = g i) :
    height f n = height g n := by
  unfold height
  apply Finset.sup_congr rfl
  intro i hi
  rw [H i (Finset.mem_range.mp hi),occ_agree H]

lemma start_history (t H : ℕ) : history t {f | startAt f t H} := by
  intro f g E
  have Q : ∀ x, occ f (t+1) x = occ g (t+1) x := occ_agree fun i hi => E i (by omega)
  have R : height f (t+1) = height g (t+1) := height_agree fun i hi => E i (by omega)
  change startAt f t H ↔ startAt g t H
  unfold startAt enters two
  simp only [Q,R,E t le_rfl]

/-- Ordinary deterministic-time independence for arbitrary finite-history events. -/
def FutureInput (μ : Measure Path) (q : ℕ → ℝ) : Prop :=
  ∀ t j (E : Set Path), MeasurableSet E → history t E →
    μ.real (E ∩ {f | survive f t j}) = μ.real E * q j

variable (μ : Measure Path) [IsProbabilityMeasure μ]

lemma total_int (N H r : ℕ) : Integrable (fun f : Path => (total f N H r : ℝ)) μ := by
  simp_rw [total_eq_sum]
  apply integrable_finset_sum
  intro t ht
  apply integrable_finset_sum
  intro j hj
  exact (integrable_const (1:ℝ)).indicator ((start_meas t H).inter (survive_meas t j))

lemma kappa_int (N : ℕ) : Integrable (fun f : Path => (kappa f N : ℝ)) μ := by
  simp_rw [kappa_eq_sum]
  apply integrable_finset_sum
  intro t ht
  exact (integrable_const (1:ℝ)).indicator (tie_meas (t+1))

lemma expected_total (q : ℕ → ℝ) (hq : FutureInput μ q) (N H r : ℕ) :
    (∫ f : Path, (total f N H r : ℝ) ∂μ) =
      (∑ t ∈ Finset.Icc 1 N, μ.real {f | startAt f t H}) * (∑ j ∈ range r, q j) := by
  simp_rw [total_eq_sum]
  rw [integral_finsetSum]
  · have E (t : ℕ) :
      (∫ f : Path, ∑ j ∈ range r,
        ({g : Path | startAt g t H} ∩ {g : Path | survive g t j}).indicator (1 : Path → ℝ) f ∂μ)
        = μ.real {f | startAt f t H} * (∑ j ∈ range r, q j) := by
      rw [integral_finsetSum]
      · simp_rw [integral_indicator_one ((start_meas t H).inter (survive_meas t _)),
          hq t _ _ (start_meas t H) (start_history t H)]
        rw [Finset.mul_sum]
      · intro j hj
        exact (integrable_const (1:ℝ)).indicator ((start_meas t H).inter (survive_meas t j))
    simp_rw [E,Finset.sum_mul]
  · intro t ht
    apply integrable_finset_sum
    intro j hj
    exact (integrable_const (1:ℝ)).indicator ((start_meas t H).inter (survive_meas t j))

lemma markov_total (N H r : ℕ) (hr : 0 < r) :
    μ.real {f | r ≤ total f N H r} ≤ (∫ f : Path, (total f N H r : ℝ) ∂μ) / (r:ℝ) := by
  have M : Measurable (fun f : Path => (total f N H r : ℝ)) := by
    simp_rw [total_eq_sum]
    exact Finset.measurable_sum _ fun t _ => Finset.measurable_sum _ fun j _ =>
      measurable_const.indicator ((start_meas t H).inter (survive_meas t j))
  let E : Set Path := {f | r ≤ total f N H r}
  have me : MeasurableSet E := by
    convert measurableSet_le (measurable_const (a := (r:ℝ))) M using 1
    ext f; simp [E]
  have hi : ∀ f : Path, E.indicator (fun _ => (r:ℝ)) f ≤ (total f N H r : ℝ) := by
    intro f
    by_cases Hf : f ∈ E
    · rw [indicator_of_mem Hf]
      exact_mod_cast Hf
    · simp [indicator_of_notMem Hf]
  have B := integral_mono ((integrable_const (r:ℝ)).indicator me) (total_int μ N H r) hi
  rw [integral_indicator me, setIntegral_const] at B
  simp only [smul_eq_mul] at B
  apply (le_div_iff₀ (by exact_mod_cast hr : 0 < (r:ℝ))).mpr
  simpa [Measure.real] using B

theorem kappa_tail (N H r : ℕ) (hr : 0 < r) :
    μ.real {f | r ≤ kappa f N} ≤ μ.real {f | H < height f (N+1)} +
      (∫ f : Path, (total f N H r : ℝ) ∂μ) / (r:ℝ) := by
  have S : {f : Path | r ≤ kappa f N} ⊆
      {f : Path | H < height f (N+1)} ∪ {f : Path | r ≤ total f N H r} := by
    intro f ht
    by_cases h : H < height f (N+1)
    · exact Or.inl h
    · right
      have B := path_cover f N H r (le_of_not_gt h)
      rw [min_eq_right ht] at B
      exact B
  exact (measureReal_mono S).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (markov_total μ N H r hr)))

theorem kappa_expect (N H : ℕ) :
    (∫ f : Path, (kappa f N : ℝ) ∂μ) ≤
      (N:ℝ)*μ.real {f | H < height f (N+1)} + (∫ f : Path, (total f N H N : ℝ) ∂μ) := by
  let E : Set Path := {f | H < height f (N+1)}
  have me : MeasurableSet E := measurableSet_lt measurable_const (height_meas _)
  have he : Integrable (E.indicator (fun _ => (N:ℝ))) μ := (integrable_const _).indicator me
  have hi : ∀ f : Path, (kappa f N : ℝ) ≤ E.indicator (fun _ => (N:ℝ)) f + total f N H N := by
    intro f
    by_cases Hf : f ∈ E
    · rw [indicator_of_mem Hf]
      have ht : (kappa f N : ℝ) ≤ N := by exact_mod_cast kappa_le f N
      exact ht.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    · rw [indicator_of_notMem Hf,zero_add]
      have B := path_cover f N H N (le_of_not_gt Hf)
      rw [min_eq_left (kappa_le f N)] at B
      exact_mod_cast B
  have B := integral_mono (kappa_int μ N) (he.add (total_int μ N H N)) hi
  change (∫ f : Path, (kappa f N : ℝ) ∂μ) ≤
    ∫ f : Path, E.indicator (fun _ => (N:ℝ)) f + (total f N H N:ℝ) ∂μ at B
  rw [integral_add he (total_int μ N H N),integral_indicator me,setIntegral_const] at B
  simpa [E,smul_eq_mul,mul_comm,Measure.real] using B

end ER

/-! Consolidated from WalkBounds.lean; unreplayed downstream module. -/
open MeasureTheory Set Finset Real Filter
namespace ER

/-- Return times and their ordinary laws: recurrence and strong Markov,
together with the two-sided first-return survival estimate. -/
structure Returns (μ : Measure Path) where
  q : ℕ → ℝ
  τ : Path → ℤ → ℕ → ℕ
  c : ℝ
  C : ℝ
  c_pos : 0 < c
  C_pos : 0 < C
  survive_law : ∀ j, q j = μ.real {f | survive f 0 j}
  survival : ∀ j : ℕ, c/√((j:ℝ)+1) ≤ q j ∧ q j ≤ 1 ∧ q j ≤ C/√((j:ℝ)+1)
  visits : ∀ᵐ f ∂μ, ∀ x i, f (τ f x i) = x ∧ occ f (τ f x i+1) x = i+1
  gaps : ∀ x k N, μ.real {f | ∀ i < k, τ f x (i+1)-τ f x i ≤ N} = (1-q N)^k
  future : FutureInput μ q

/-- Classical recurrence, return-time law and strong Markov on SSRW. -/
def ReturnInput : Prop :=
  ∀ μ : Measure Path, IsProbabilityMeasure μ → WalkLaw μ → Nonempty (Returns μ)

/-- The classical infinitely-many-ties observation, in inclusive local time. -/
def InfTiesInput : Prop :=
  ∀ μ : Measure Path, IsProbabilityMeasure μ → WalkLaw μ →
    ∀ᵐ f ∂μ, ∀ n : ℕ, ∃ t > n, tie f (t+1)

lemma cap_sum {μ : Measure Path} (R : Returns μ) (r : ℕ) :
    (∑ j ∈ range r, R.q j) ≤ 2*R.C*√(r:ℝ) := by
  calc
    _ ≤ ∑ j ∈ range r, R.C*((j:ℝ)+1)^(-(1/2:ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,← div_eq_mul_inv]
      exact (R.survival j).2.2
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      calc
        _ ≤ R.C*(2*√(r:ℝ)) := mul_le_mul_of_nonneg_left (sum_half r) R.C_pos.le
        _ = _ := by ring

theorem walk_budget (D : RowInput) (T : TothInput D) (BH : HoeffdingInput)
    (μ : Measure Path) [IsProbabilityMeasure μ] (hw : WalkLaw μ)
    (R : Realization μ) (hr : ReflectInput)
    {e : ℝ} (he : 0 < e) (he' : e < 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ N H : ℕ, (∑ t ∈ Finset.Icc 1 N, μ.real {f | startAt f t H}) ≤
      C*(H:ℝ)^(1/2+3*e) := by
  obtain ⟨C,hC,H⟩ := actual_height D T BH μ R he he'
  have refl := hr μ inferInstance hw
  refine ⟨4*C,by positivity,?_⟩
  intro N K
  exact (entrance_count μ hw.1 N K).trans
    (sym_total (fun h x => μ.real (hitEvent x h)) (fun _ _ => ENNReal.toReal_nonneg)
      (fun h x => hit_refl μ refl x h) hC.le he N K
      (fun h hh => H h (Finset.mem_Icc.mp hh).1 (range (N+1))))

noncomputable def maxerr (c : ℝ) (N H : ℕ) : ℝ :=
  (2*(N:ℝ)+1)*exp (-c*((H:ℝ)-1)/√((N:ℝ)+1))

theorem quantitative (D : RowInput) (T : TothInput D) (BH : HoeffdingInput)
    (μ : Measure Path) [IsProbabilityMeasure μ] (hw : WalkLaw μ)
    (R : Realization μ) (RR : Returns μ) (hr : ReflectInput)
    {e : ℝ} (he : 0 < e) (he' : e < 1/8) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ N H r : ℕ, 0 < H → 0 < r →
        μ.real {f | r ≤ kappa f N} ≤ maxerr c N H + C*(H:ℝ)^(1/2+3*e)/√(r:ℝ)) ∧
      (∀ N H : ℕ, 0 < H →
        (∫ f : Path, (kappa f N : ℝ) ∂μ) ≤ N*maxerr c N H + C*√(N:ℝ)*(H:ℝ)^(1/2+3*e)) := by
  obtain ⟨C,hC,HB⟩ := walk_budget D T BH μ hw R hr he he'
  have Hmax (N H : ℕ) (hH : 0 < H) : μ.real {f | H < height f (N+1)} ≤ maxerr RR.c N H := by
    have HM := max_tail μ RR.τ RR.q RR.c (by
      filter_upwards [hw.1,RR.visits] with f hf hv
      exact ⟨hf.1,hf.2,hv⟩) RR.gaps (fun n => ⟨(RR.survival n).1,(RR.survival n).2.1⟩) N H hH
    exact (measureReal_mono (fun f hf => le_of_lt (show H < height f (N+1) from hf)) (measure_ne_top μ _)).trans HM
  have E (N H r : ℕ) : (∫ f : Path, (total f N H r : ℝ) ∂μ) ≤
      (2*C*RR.C)*√(r:ℝ)*(H:ℝ)^(1/2+3*e) := by
    rw [expected_total μ RR.q RR.future]
    calc
      _ ≤ C*(H:ℝ)^(1/2+3*e)*(2*RR.C*√(r:ℝ)) :=
        mul_le_mul (HB N H) (cap_sum RR r)
          (Finset.sum_nonneg fun j _ => (div_nonneg RR.c_pos.le (sqrt_nonneg _)).trans (RR.survival j).1)
          (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ = _ := by ring
  refine ⟨2*C*RR.C,RR.c,mul_pos (mul_pos (by norm_num) hC) RR.C_pos,RR.c_pos,?_,?_⟩
  · intro N H r hH hR
    refine (kappa_tail μ N H r hR).trans (add_le_add (Hmax N H hH) ?_)
    have hp : (0:ℝ) < r := by exact_mod_cast hR
    have hs : 0 < √(r:ℝ) := sqrt_pos.mpr hp
    apply (div_le_div_iff₀ hp hs).mpr
    calc
      _ ≤ (2*C*RR.C)*√(r:ℝ)*(H:ℝ)^(1/2+3*e)*√(r:ℝ) :=
        mul_le_mul_of_nonneg_right (E N H r) hs.le
      _ = (2*C*RR.C)*(H:ℝ)^(1/2+3*e)*(√(r:ℝ))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hp.le]
  · intro N H hH
    exact (kappa_expect μ N H).trans (add_le_add (mul_le_mul_of_nonneg_left (Hmax N H hH) (Nat.cast_nonneg _)) (E N H N))
end ER

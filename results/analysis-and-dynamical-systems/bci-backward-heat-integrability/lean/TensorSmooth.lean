import SmoothSeriesProof
import Mathlib.Topology.Algebra.Module.Equiv
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
/-- Classical iterated Fréchet Leibniz norm inequality.
Precisely the real-valued specialization of pinned Mathlib
Analysis.Calculus.ContDiff.Bounds.norm_iteratedFDeriv_mul_le
(with N=m); that module is not cached. -/
def LeibnizBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f h : E → ℝ)
    (m : ℕ) (x : E), ContDiff ℝ m f → ContDiff ℝ m h →
    ‖iteratedFDeriv ℝ m (fun y => f y*h y) x‖ ≤
      ∑ i ∈ Finset.range (m+1),
        (m.choose i : ℝ)*‖iteratedFDeriv ℝ i f x‖*‖iteratedFDeriv ℝ (m-i) h x‖
theorem bounded_decay_general {X Y : Type} [TopologicalSpace X] [NormedAddCommGroup Y]
    {v : X → Y} (hc : Continuous v) (hd : Tendsto v (cocompact X) (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖v x‖ ≤ C := by
  have he : ∀ᶠ x in cocompact X, ‖v x‖ < 1 := by
    simpa only [norm_zero] using hd.norm.eventually (gt_mem_nhds (show ‖(0:Y)‖<1 by norm_num))
  obtain ⟨K,hK,hsub⟩ := mem_cocompact.mp he
  obtain ⟨B,hB⟩ := (hK.image hc.norm).bddAbove
  refine ⟨max 1 B,(zero_le_one.trans (le_max_left _ _)),fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  · exact (le_of_lt (hsub hx)).trans (le_max_left _ _)
theorem derivative_global_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : SmoothZero f) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C :=
  bounded_decay_general (hf.1.continuous_iteratedFDeriv (by exact_mod_cast (show (m:ℕ∞) ≤ ⊤ from le_top))) (hf.2 m)
theorem norm_linear_comp_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (l : E →L[ℝ] F) {v : F → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m (v ∘ l) x‖ ≤ ‖iteratedFDeriv ℝ m v (l x)‖ * ‖l‖^m := by
  rw [l.iteratedFDeriv_comp_right hv x (i:=m) (by exact_mod_cast (show (m:ℕ∞) ≤ ⊤ from le_top))]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ m v (l x)).norm_compContinuousLinearMap_le (fun _ => l)
theorem norm_fst_derivative {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : E → ℝ} (hv : SmoothZero v)
    (m : ℕ) (x : E×F) :
    ‖iteratedFDeriv ℝ m (v ∘ Prod.fst) x‖ ≤ ‖iteratedFDeriv ℝ m v x.1‖ := by
  have h := norm_linear_comp_le (ContinuousLinearMap.fst ℝ E F) hv.1 m x
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by change ‖z.1‖ ≤ 1*‖z‖; simpa only [one_mul] using norm_fst_le z))))
theorem norm_snd_derivative {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : F → ℝ} (hv : SmoothZero v)
    (m : ℕ) (x : E×F) :
    ‖iteratedFDeriv ℝ m (v ∘ Prod.snd) x‖ ≤ ‖iteratedFDeriv ℝ m v x.2‖ := by
  have h := norm_linear_comp_le (ContinuousLinearMap.snd ℝ E F) hv.1 m x
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by change ‖z.2‖ ≤ 1*‖z‖; simpa only [one_mul] using norm_snd_le z))))
theorem decay_product {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {a : E → ℝ} {b : F → ℝ} {A B : ℝ}
    (ha : Tendsto a (cocompact E) (𝓝 0)) (hb : Tendsto b (cocompact F) (𝓝 0))
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ y, 0 ≤ b y)
    (haB : ∀ x, a x ≤ A) (hbB : ∀ y, b y ≤ B) :
    Tendsto (fun z : E×F => a z.1*b z.2) (cocompact (E×F)) (𝓝 0) := by
  rw [← Filter.coprod_cocompact, Filter.coprod]
  apply Tendsto.sup
  · have h := (ha.comp (tendsto_comap (f:=(Prod.fst : E×F → E)))).mul_const B
    apply squeeze_zero (fun z : E×F => mul_nonneg (ha0 z.1) (hb0 z.2))
      (fun z : E×F => mul_le_mul_of_nonneg_left (hbB z.2) (ha0 z.1))
    simpa only [zero_mul,Function.comp_apply] using h
  · have h := (hb.comp (tendsto_comap (f:=(Prod.snd : E×F → F)))).const_mul A
    apply squeeze_zero (fun z : E×F => mul_nonneg (ha0 z.1) (hb0 z.2))
      (fun z : E×F => mul_le_mul_of_nonneg_right (haB z.1) (hb0 z.2))
    simpa only [mul_zero,Function.comp_apply] using h
theorem smoothZero_tensor (leib : LeibnizBound)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} {h : F → ℝ}
    (hf : SmoothZero f) (hh : SmoothZero h) :
    SmoothZero (fun x : E×F => f x.1 * h x.2) := by
  have hf' : ContDiff ℝ (⊤ : ℕ∞) (f ∘ (Prod.fst : E×F → E)) :=
    hf.1.comp contDiff_fst
  have hh' : ContDiff ℝ (⊤ : ℕ∞) (h ∘ (Prod.snd : E×F → F)) :=
    hh.1.comp contDiff_snd
  refine ⟨hf'.mul hh',fun m => ?_⟩
  let V : ℕ → E×F → ℝ := fun i x =>
    (m.choose i : ℝ)*‖iteratedFDeriv ℝ i f x.1‖*‖iteratedFDeriv ℝ (m-i) h x.2‖
  have hV (i : ℕ) : Tendsto (V i) (cocompact (E×F)) (𝓝 0) := by
    obtain ⟨A,hA,hAB⟩ := derivative_global_bound hf i
    obtain ⟨B,hB,hBB⟩ := derivative_global_bound hh (m-i)
    have hdec := decay_product (by simpa only [norm_zero] using (hf.2 i).norm)
      (by simpa only [norm_zero] using (hh.2 (m-i)).norm)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hAB hBB
    have H := hdec.const_mul (m.choose i : ℝ)
    have heq : V i = fun x => (m.choose i : ℝ)*
        (‖iteratedFDeriv ℝ i f x.1‖*‖iteratedFDeriv ℝ (m-i) h x.2‖) := by
      funext x; dsimp [V]; ring
    rw [heq]
    simpa only [mul_zero] using H
  have hsum : Tendsto (fun x => ∑ i ∈ Finset.range (m+1), V i x)
      (cocompact (E×F)) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (m+1)) (fun i _ => hV i)
  apply squeeze_zero_norm (a := fun x => ∑ i ∈ Finset.range (m+1), V i x) _ hsum
  intro x
  have hL := leib (E×F) (f ∘ Prod.fst) (h ∘ Prod.snd) m x
    (hf'.of_le (by exact_mod_cast (show (m:ℕ∞) ≤ ⊤ from le_top))) (hh'.of_le (by exact_mod_cast (show (m:ℕ∞) ≤ ⊤ from le_top)))
  refine hL.trans (Finset.sum_le_sum (fun i _ => ?_))
  dsimp [V]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_fst_derivative hf i x) (Nat.cast_nonneg _))
    (norm_snd_derivative hh (m-i) x) (norm_nonneg _) (by positivity)
theorem smoothZero_equiv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {f : F → ℝ}
    (hf : SmoothZero f) : SmoothZero (f ∘ e) := by
  refine ⟨hf.1.comp_continuousLinearMap (g:=e.toContinuousLinearMap),fun m => ?_⟩
  have he : Tendsto e (cocompact E) (cocompact F) := e.toHomeomorph.map_cocompact.le
  have hd := ((hf.2 m).comp he).norm.mul_const (‖e.toContinuousLinearMap‖^m)
  apply squeeze_zero_norm (a := fun x => ‖iteratedFDeriv ℝ m f (e x)‖ * ‖e.toContinuousLinearMap‖^m)
    (fun x => norm_linear_comp_le e.toContinuousLinearMap hf.1 m x)
  simpa only [norm_zero,zero_mul,Function.comp_apply] using hd
end
end BCI

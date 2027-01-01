import Density
import Mathlib.MeasureTheory.Measure.OpenPos
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal Interval

namespace DLS
noncomputable section
set_option maxHeartbeats 1500000

lemma logLik_tendsto {n : ℕ} {f : ℝ→ℝ} (hc : Continuous (logf f))
    {s : ℕ→Fin (n+1)→ℝ} {a : Fin (n+1)→ℝ} {r : ℕ→ℝ} {t : ℝ}
    (hs : Tendsto s atTop (𝓝 a)) (hr : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun m => logLik f (s m) (r m)) atTop (𝓝 (logLik f a t)) := by
  unfold logLik
  apply tendsto_finsetSum
  intro i hi
  exact hc.continuousAt.tendsto.comp (((continuous_apply i).continuousAt.tendsto.comp hs).sub hr)
lemma location_sample_bound {n : ℕ} {f : ℝ→ℝ} (hc : Continuous (logf f))
    (hp : ProperNeg (logf f)) (B : ℝ) :
    ∃ R : ℝ, 0<R ∧ ∀ x : Fin (n+1)→ℝ, (∀ i, |x i|≤B) →
      ∀ t, MaxAt (logLik f x) t → |t|≤R := by
  obtain ⟨R,hR,h⟩ := empirical_max_bounded (k:=1) (F:=fun _ => logf f) (fun _=>hc) (fun _=>hp) B
  refine ⟨R,hR,?_⟩
  intro x hx t ht
  have he : MaxAt (empiricalLog (fun _ : Fin 1 => logf f) (fun i : Fin (n+1) => (0,x i))) (-t) := by
    intro v
    unfold empiricalLog empirical
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa [logLik,sub_neg_eq_add,sub_eq_add_neg] using ht (-v)
  simpa only [abs_neg] using h n (fun i => (0,x i)) hx (-t) he
lemma location_good_closed {n : ℕ} {f g : ℝ→ℝ} (hf : Continuous (logf f))
    (hg : Continuous (logf g)) (hp : ProperNeg (logf f)) :
    IsClosed {x : Fin (n+1)→ℝ | GoodLocation f g x} := by
  apply IsSeqClosed.isClosed
  intro s a hs hlim
  have hcoord (i : Fin (n+1)) : Tendsto (fun m=>s m i) atTop (𝓝 (a i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hlim
  let B := 1+∑ i, |a i|
  have hB : ∀ᶠ m in atTop, ∀ i, |s m i|≤B := by
    rw [eventually_all]
    intro i
    filter_upwards [Metric.tendsto_nhds.mp (hcoord i) 1 zero_lt_one] with m hm
    have H := abs_add_le (s m i-a i) (a i)
    rw [sub_add_cancel] at H
    rw [Real.dist_eq] at hm
    have h1 : |a i|≤∑ j, |a j| := Finset.single_le_sum (f:=fun j : Fin (n+1)=>|a j|) (fun j _=>abs_nonneg _) (Finset.mem_univ i)
    dsimp [B]; linarith
  obtain ⟨R,hR,hbound⟩ := location_sample_bound (n:=n) hf hp B
  have hs' (m : ℕ) : GoodLocation f g (s m) := hs m
  choose t htF htG using hs'
  have htB : ∀ᶠ m in atTop, t m ∈ Icc (-R) R := by
    filter_upwards [hB] with m hm
    exact abs_le.mp (hbound (s m) hm (t m) (htF m))
  obtain ⟨r,hr,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq' htB.frequently
  have hsample := hlim.comp hφ.tendsto_atTop
  refine ⟨r,?_ ,?_⟩
  · intro v
    have h1 := logLik_tendsto hf hsample (tendsto_const_nhds (x:=v))
    have h2 := logLik_tendsto hf hsample ht
    exact le_of_tendsto_of_tendsto' h1 h2 (fun m => htF (φ m) v)
  · intro v
    have h1 := logLik_tendsto hg hsample (tendsto_const_nhds (x:=v))
    have h2 := logLik_tendsto hg hsample ht
    exact le_of_tendsto_of_tendsto' h1 h2 (fun m => htG (φ m) v)
theorem location_ae_to_all {f g : ℝ→ℝ} (hf : Continuous (logf f))
    (hg : Continuous (logf g)) (hp : ProperNeg (logf f))
    (hae : ∀ n : ℕ, ∀ᵐ x : Fin (n+1)→ℝ ∂volume, GoodLocation f g x) :
    CommonLocation f g := by
  intro n x
  have hc := location_good_closed (n:=n) hf hg hp
  have hd := Measure.dense_of_ae (hae n)
  have he : {x : Fin (n+1)→ℝ | GoodLocation f g x}=univ := by rw [← hc.closure_eq,hd.closure_eq]
  have H : x∈{x : Fin (n+1)→ℝ | GoodLocation f g x} := by rw [he]; exact mem_univ _
  exact H
theorem location_characterization_ae (f g : ℝ→ℝ) (hf : Density f) (hg : Density g)
    (hcf : Continuous f) (hcg : Continuous g) (hv : Vanishes f) (hE : CompactEmpiricalApprox 1)
    (hae : ∀ n : ℕ, ∀ᵐ x : Fin (n+1)→ℝ ∂volume, GoodLocation f g x) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ x, g x=C*(f x)^c :=
  location_characterization f g hf hg hcf hcg hv hE
    (location_ae_to_all (log_cont hcf hf.2.2) (log_cont hcg hg.2.2) (vanishing_proper_log hf.2.2 hv) hae)

#print axioms location_characterization_ae
end
end DLS

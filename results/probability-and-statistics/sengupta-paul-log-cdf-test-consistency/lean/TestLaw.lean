import StatMeasure
import SortLaw
import Cut
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace SP
noncomputable section

def ext (n : ℕ) (v : Fin n→ℝ) (j : ℕ) : ℝ :=
  if h : 0 < j ∧ j ≤ n then v ⟨j-1,by omega⟩ else 0
lemma ext_meas (n j : ℕ) : Measurable (fun v => ext n v j) := by
  by_cases h : 0 < j ∧ j ≤ n
  · simpa only [ext,dif_pos h] using (measurable_pi_apply (⟨j-1,by omega⟩ : Fin n))
  · simpa only [ext,dif_neg h] using (measurable_const : Measurable (fun _ : Fin n→ℝ => (0:ℝ)))
lemma ext_uv (n j : ℕ) (q : ℝ→ℝ) (ω : Ω) (hj : 0 < j) (hjn : j ≤ n) :
    ext n (fun i => q (uv n ω i)) j = q (uni ω n j) := by
  rw [ext,dif_pos ⟨hj,hjn⟩]
  congr 1
  unfold uv
  have E : j-1+1 = j := by omega
  rw [E]

lemma rank_congr {n j : ℕ} {x x' : ℕ→ℝ} (h : ∀ l, 0 < l → l ≤ n → x l = x' l)
    (hj : 0 < j) (hjn : j ≤ n) : rankR n x j = rankR n x' j := by
  unfold rankR
  apply Finset.sum_congr rfl
  intro l hl
  have H := Finset.mem_Icc.mp hl
  rw [h l (by omega) H.2, h j hj hjn]

lemma test_congr {n : ℕ} {x x' : ℕ→ℝ} (w : ℕ→ℝ) (h : ∀ l, 0 < l → l ≤ n → x l = x' l) :
    test n x w = test n x' w := by
  unfold test
  apply Finset.sup'_congr (Tne n) rfl
  rintro ⟨i,j,k⟩ hp
  have Hk := ((Tmem n i j k).1 hp).2.2
  by_cases H : 0 < i ∧ i < j ∧ j < k
  · have hi := h i H.1 (by omega)
    have hj := h j (by omega) (by omega)
    have hk := h k (by omega) Hk
    have vi : ordY n x i = ordY n x' i := by rw [ordY,ordY,rank_congr h H.1 (by omega)]
    have vj : ordY n x j = ordY n x' j := by rw [ordY,ordY,rank_congr h (by omega) (by omega)]
    have vk : ordY n x k = ordY n x' k := by rw [ordY,ordY,rank_congr h (by omega) Hk]
    simp only [tiedVal,valid,Prod.fst,Prod.snd,hi,hj,hk,chord,frac,vi,vj,vk]
  · have A (z : ℕ→ℝ) : ¬valid z (i,j,k) := fun h => H ⟨h.1,h.2.1,h.2.2.1⟩
    simp [tiedVal,A]

lemma stat_congr {n : ℕ} {x x' : ℕ→ℝ} (y w : ℕ→ℝ) (h : ∀ l, 0 < l → l ≤ n → x l = x' l) :
    stat n x y w = stat n x' y w := by
  unfold stat
  apply Finset.sup'_congr (Tne n) rfl
  rintro ⟨i,j,k⟩ hp
  have Hk := ((Tmem n i j k).1 hp).2.2
  by_cases H : 0 < i ∧ i < j ∧ j < k
  · simp [val,H.1,H.2.1,H.2.2,chord,frac,h i H.1 (by omega),h j (by omega) (by omega),h k (by omega) Hk]
  · simp [val,H]

def sampleTest (n : ℕ) (w : ℕ→ℝ) (v : Fin n→ℝ) := test n (ext n v) w
lemma sampleTest_meas (n : ℕ) (w : ℕ→ℝ) : Measurable (sampleTest n w) :=
  test_meas (ext_meas n) n w

def D (q : ℝ→ℝ) (w : ℕ→ℕ→ℝ) (n : ℕ) (ω : Ω) :=
  test n (fun j => q (uni ω n j)) (w n)
lemma D_meas {q : ℝ→ℝ} (hm : Measurable q) (w : ℕ→ℕ→ℝ) (n : ℕ) :
    Measurable (D q w n) := test_meas (fun j => hm.comp (uni_meas n j)) n _
lemma D_law (h : SpacingInput) (q : ℝ→ℝ) (hm : Measurable q) (hq : MonotoneOn q (Ioo 0 1))
    (P : Measure ℝ) [IsProbabilityMeasure P] (hp : U.map q = P) (w : ℕ→ℕ→ℝ) (n : ℕ) :
    μ.map (D q w n) = (orderLaw P n).map (sampleTest n (w n)) := by
  have Hmeas : Measurable (fun (ω : Ω) (i : Fin n) => q (uv n ω i)) :=
    measurable_pi_iff.mpr fun i => hm.comp (uni_meas n (i.val+1))
  rw [← sampleLaw h q hm hq P hp n, Measure.map_map (sampleTest_meas n (w n)) Hmeas]
  congr 1; funext ω
  exact test_congr (w n) (fun j hj hjn => (ext_uv n j q ω hj hjn).symm)
lemma D_tail (h : SpacingInput) (q : ℝ→ℝ) (hm : Measurable q) (hq : MonotoneOn q (Ioo 0 1))
    (P : Measure ℝ) [IsProbabilityMeasure P] (hp : U.map q = P) (w : ℕ→ℕ→ℝ) (n : ℕ) (a : ℝ) :
    Cut.tail μ (D q w n) a = Cut.tail (orderLaw P n) (sampleTest n (w n)) a := by
  have H := D_law h q hm hq P hp w n
  have J := congrArg (fun m : Measure ℝ => m (Ioi a)) H
  rw [Measure.map_apply (D_meas hm w n) measurableSet_Ioi,
    Measure.map_apply (sampleTest_meas n (w n)) measurableSet_Ioi] at J
  exact J
end
end SP

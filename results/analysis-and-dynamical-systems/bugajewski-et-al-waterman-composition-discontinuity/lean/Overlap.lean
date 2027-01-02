import Slope
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal
namespace WaterSlope
noncomputable section
def cell (x r : ℝ) (k : ℕ) := Ioc (x+((k:ℝ)+1)*r) (x+r+((k:ℝ)+1)*r)
lemma overlap (x r : ℝ) (hr : 0 < r) (N : ℕ) (U : Set ℝ)
    (hu : MeasurableSet U) (hf : volume U ≠ ∞) :
    ∑ k ∈ Finset.range N, volume.real (cell x r k ∩ U) ≤ volume.real U := by
  let A := fun k => cell x r k ∩ U
  have sep : ∀ i j : ℕ, i < j → Disjoint (A i) (A j) := by
    intro i j hij
    have h : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    rw [Set.disjoint_left]
    intro y hy hz
    have h1 : y ≤ x+r+((i:ℝ)+1)*r := hy.1.2
    have h2 : x+((j:ℝ)+1)*r < y := hz.1.1
    linarith [mul_le_mul_of_nonneg_right h hr.le]
  have hd : Set.PairwiseDisjoint (↑(Finset.range N)) A := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with e|e
    · exact sep i j e
    · exact (sep j i e).symm
  have hm : ∀ k ∈ Finset.range N, MeasurableSet (A k) :=
    fun _ _ => measurableSet_Ioc.inter hu
  rw [← measureReal_biUnion_finset hd hm (fun _ _ => measure_ne_top_of_subset inter_subset_right hf)]
  exact measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_right) hf

lemma choose_shift (x : ℕ → ℝ) (r : ℝ) (hr : 0 < r) (M N : ℕ) (hn : 0 < N)
    (U : Set ℝ) (hu : MeasurableSet U) (hf : volume U ≠ ∞) :
    ∃ k < N, (N:ℝ)*(∑ i ∈ Finset.range M, volume.real (cell (x i) r k ∩ U))
      ≤ (M:ℝ)*volume.real U := by
  let f := fun k => ∑ i ∈ Finset.range M, volume.real (cell (x i) r k ∩ U)
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image (Finset.range N) f (Finset.nonempty_range_iff.mpr hn.ne')
  refine ⟨k,Finset.mem_range.mp hk,?_⟩
  calc
    _ = ∑ _j ∈ Finset.range N, f k := by simp [f]
    _ ≤ ∑ j ∈ Finset.range N, f j := Finset.sum_le_sum hmin
    _ ≤ ∑ _i ∈ Finset.range M, volume.real U := by
      unfold f
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ => overlap (x i) r hr N U hu hf
    _ = _ := by simp

def oddRings (U : ℕ → Set ℝ) := ⋃ j : ℕ, U (2*j+1) \ U (2*j+2)
lemma outside (U : ℕ → Set ℝ) (hm : Antitone U) (j : ℕ) :
    U (2*j) ∩ oddRings U ⊆ U (2*j+1) := by
  rintro x ⟨h,hx⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx
  by_cases he : k < j
  · exact (hk.2 (hm (by omega : 2*k+2 ≤ 2*j) h)).elim
  · exact hm (by omega : 2*j+1 ≤ 2*k+1) hk.1

lemma contrast (U : ℕ → Set ℝ) (hm : Antitone U) (j : ℕ)
    (I J : Set ℝ) (hI : I ⊆ U (2*j+1)) (hJ : J ⊆ U (2*j))
    (hi : volume I ≠ ∞) (hj : volume J ≠ ∞) :
    volume.real I - volume.real (I ∩ U (2*j+2)) - volume.real (J ∩ U (2*j+1))
       ≤ volume.real (I ∩ oddRings U) - volume.real (J ∩ oddRings U) := by
  have hsub : I ⊆ (I ∩ oddRings U) ∪ (I ∩ U (2*j+2)) := by
    intro x hx
    by_cases hh : x ∈ U (2*j+2)
    · exact Or.inr ⟨hx,hh⟩
    · exact Or.inl ⟨hx,mem_iUnion.mpr ⟨j,hI hx,hh⟩⟩
  have a := (measureReal_mono (μ:=volume) hsub
    (measure_ne_top_of_subset (union_subset inter_subset_left inter_subset_left) hi)).trans
    (measureReal_union_le _ _)
  have b : volume.real (J ∩ oddRings U) ≤ volume.real (J ∩ U (2*j+1)) :=
    measureReal_mono (fun _ hx => ⟨hx.1,outside U hm j ⟨hJ hx.1,hx.2⟩⟩)
      (measure_ne_top_of_subset inter_subset_left hj)
  linarith
end
end WaterSlope

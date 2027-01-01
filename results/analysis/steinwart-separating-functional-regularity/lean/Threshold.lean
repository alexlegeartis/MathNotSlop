import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

namespace Steinwart

/-- Positivity and the two strict cutoff equivalences force continuity, including at a zero. -/
theorem cutoff_cont (J : Set ℝ) (f c : ℝ → ℝ)
    (h0 : ∀ r ∈ J, 0 ≤ f r)
    (hu : ∀ r ∈ J, ∀ u > 0, u < f r ↔ r < c u)
    (hd : ∀ r ∈ J, ∀ u > 0, f r < u ↔ c u < r) :
    ContinuousOn f J := by
  intro r hr
  apply tendsto_order.2
  constructor
  · intro l hl
    by_cases h : l < 0
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact lt_of_lt_of_le h (h0 s hs)
    · obtain ⟨u, hlu, hur⟩ := exists_between hl
      have up : 0 < u := lt_of_le_of_lt (le_of_not_gt h) hlu
      have hrc : r < c u := (hu r hr u up).1 hur
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrc)] with s hs hsc
      exact hlu.trans ((hu s hs u up).2 hsc)
  · intro u hr'
    have up : 0 < u := lt_of_le_of_lt (h0 r hr) hr'
    have hcr : c u < r := (hd r hr u up).1 hr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hcr)] with s hs hcs
    exact (hd s hs u up).2 hcs

theorem cutoff_anti (J : Set ℝ) (f c : ℝ → ℝ)
    (h0 : ∀ r ∈ J, 0 ≤ f r)
    (hu : ∀ r ∈ J, ∀ u > 0, u < f r ↔ r < c u)
    (hd : ∀ r ∈ J, ∀ u > 0, f r < u ↔ c u < r) :
    AntitoneOn f J := by
  intro r hr s hs hrs
  by_contra! h
  obtain ⟨u, hru, hus⟩ := exists_between h
  have up : 0 < u := lt_of_le_of_lt (h0 r hr) hru
  exact (not_lt_of_ge hrs) (((hu s hs u up).1 hus).trans ((hd r hr u up).1 hru))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every convex density domain with an oriented separating family has these cutoffs. -/
theorem positive_cutoff
    (B : Set E) (G : E → ℝ) (J : Set ℝ)
    (K : ℝ → E →L[ℝ] ℝ) (m x : E)
    (hB : Convex ℝ B) (hm : m ∈ B) (hx : x ∈ B)
    (ha : ∀ r ∈ J, K r m = -1)
    (hpos : ∀ r ∈ J, ∀ y ∈ B, 0 < K r y ↔ r < G y)
    (hneg : ∀ r ∈ J, ∀ y ∈ B, K r y < 0 ↔ G y < r) :
    let f := fun r => max (K r x) 0
    let c := fun u : ℝ => G ((u / (1 + u)) • m + (1 / (1 + u)) • x)
    ContinuousOn f J ∧ AntitoneOn f J := by
  dsimp only
  have hmemb (u : ℝ) (hu : 0 < u) :
      (u / (1 + u)) • m + (1 / (1 + u)) • x ∈ B := by
    apply hB hm hx
    · positivity
    · positivity
    · field_simp <;> ring
  have heval (r : ℝ) (hr : r ∈ J) (u : ℝ) (hu : 0 < u) :
      K r ((u / (1 + u)) • m + (1 / (1 + u)) • x) = (K r x - u) / (1 + u) := by
    simp [ha r hr]
    field_simp
    ring
  have hp (r : ℝ) (hr : r ∈ J) (u : ℝ) (hu : 0 < u) :
      u < max (K r x) 0 ↔ r < G ((u / (1 + u)) • m + (1 / (1 + u)) • x) := by
    rw [← hpos r hr _ (hmemb u hu), heval r hr u hu, lt_max_iff]
    rw [or_iff_left (not_lt_of_ge hu.le), div_pos_iff_of_pos_right (by positivity), sub_pos]
  have hn (r : ℝ) (hr : r ∈ J) (u : ℝ) (hu : 0 < u) :
      max (K r x) 0 < u ↔ G ((u / (1 + u)) • m + (1 / (1 + u)) • x) < r := by
    rw [← hneg r hr _ (hmemb u hu), heval r hr u hu, max_lt_iff]
    rw [and_iff_left hu, div_neg_iff, or_iff_right (by intro h; linarith [h.2]), and_iff_left (by positivity), sub_neg]
  exact ⟨cutoff_cont J _ _ (fun r hr => le_max_right _ _) hp hn,
         cutoff_anti J _ _ (fun r hr => le_max_right _ _) hp hn⟩

end Steinwart

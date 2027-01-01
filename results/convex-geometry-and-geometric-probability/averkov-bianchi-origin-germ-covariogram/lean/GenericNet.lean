import Density
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Basic
open Set Metric

theorem finite_generic_net {S : Type} [MetricSpace S] [CompactSpace S]
    (good : ∀ n : ℕ, Set (Fin n → S)) (hg : ∀ n, Dense (good n))
    {ε : ℝ} (he : 0 < ε) :
    ∃ n, ∃ f ∈ good n, ∀ x : S, ∃ i, dist x (f i) < ε := by
  classical
  obtain ⟨t, _, ht, hc⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (univ : Set S)) (half_pos he)
  letI := ht.fintype
  let e := Fintype.equivFin t
  let g : Fin (Fintype.card t) → S := fun i => (e.symm i).val
  obtain ⟨f, hf, hgf⟩ := (hg _).exists_dist_lt g (half_pos he)
  refine ⟨_, f, hf, fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hc (mem_univ x))
  let i := e ⟨y,hy⟩
  have hgi : g i = y := by simp [g,i]
  have h1 : dist x (g i) < ε/2 := by rw [hgi]; exact mem_ball.mp hxy
  exact ⟨i, (dist_triangle x (g i) (f i)).trans_lt
    ((add_lt_add h1 ((dist_le_pi_dist g f i).trans_lt hgf)).trans_eq (add_halves ε))⟩

import RealDistance
import Mathlib.Data.Finset.Card

namespace OSP.LonelyRunner

private theorem mem_original (v : ℕ) : v ∈ original ↔ 1 ≤ v ∧ v ≤ 15 := by
  simp only [original, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro h
    exact ⟨v-1, by omega, by omega⟩

private theorem mem_kept (V : Finset ℕ) (v : ℕ) :
    v ∈ kept (original.filter (fun x => decide (x ∉ V))) ↔
      v ∈ V ∧ v ∈ original := by
  by_cases hb : v ∈ original <;> simp [kept, hb]

theorem five_replacement_family_of_checked_certificate
    (times : List (ℕ × ℕ)) (hpos : ∀ t ∈ times, 0 < t.2)
    (cert : FiveReplacementCertificate times)
    (V : Finset ℕ) (hV : V.card = 15)
    (hrange : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 256)
    (hbase : 10 ≤ (V ∩ original.toFinset).card) :
    ∃ t : ℝ, ∀ v ∈ V, separated ((v : ℝ) * t) := by
  classical
  let removed := original.filter (fun x => decide (x ∉ V))
  let extra := (V \ original.toFinset).toList
  have hrsub : removed.Sublist original := List.filter_sublist
  have hrcard : removed.length = 15 - (V ∩ original.toFinset).card := by
    have hu : original.Nodup := by decide
    have hu' : removed.Nodup := hrsub.nodup hu
    have hset : removed.toFinset = original.toFinset \ V := by
      ext x
      simp only [removed, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
        Finset.mem_sdiff]
    have hb : original.toFinset.card = 15 := by decide
    rw [← List.toFinset_card_of_nodup hu', hset, Finset.card_sdiff, hb]
  have hextra : extra.length = 15 - (V ∩ original.toFinset).card := by
    dsimp [extra]
    rw [Finset.length_toList, Finset.card_sdiff, hV, Finset.inter_comm]
  have herr : ∀ v ∈ extra, 16 ≤ v ∧ v ≤ 256 := by
    intro v hv
    have hv' : v ∈ V ∧ v ∉ original := by
      simpa only [extra, Finset.mem_toList, Finset.mem_sdiff, List.mem_toFinset] using hv
    have h := hrange v hv'.1
    rw [mem_original] at hv'
    omega
  obtain ⟨pt,_,hpt,hgood⟩ := five_replacements_from_certificate times hpos cert
    removed extra hrsub (by omega) (by omega) herr
  refine ⟨(pt.1 : ℝ) / (pt.2 : ℝ), ?_⟩
  intro v hv
  apply (goodTime_iff_separated v pt.1 pt.2 hpt).mp
  apply hgood v
  apply List.mem_append.mpr
  by_cases hb : v ∈ original
  · exact Or.inl ((mem_kept V v).mpr ⟨hv,hb⟩)
  · exact Or.inr (by simp [extra, Finset.mem_sdiff, hv, hb])

end OSP.LonelyRunner
#print axioms OSP.LonelyRunner.five_replacement_family_of_checked_certificate

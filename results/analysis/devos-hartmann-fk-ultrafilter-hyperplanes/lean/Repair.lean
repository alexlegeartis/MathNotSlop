import Raw
import BaireFlip
import Triple
open Filter Set Topology Finset
namespace FKHyper
noncomputable section

lemma rawSlice_inv (E : Submodule ℂ Seq)
    (hE : ∀ x, finiteSeq x → x∈E) :
    ∀ x y : Bits, (∀ᶠ n in atTop, x n = y n) → x∈rawSlice E → y∈rawSlice E := by
  intro x y he hx
  have H : finiteSeq (rawBit y-rawBit x) := he.mono (by intro n hn; simp [rawBit,hn])
  change rawBit y∈E
  have K := E.add_mem (hE _ H) hx
  simpa only [sub_add_cancel] using K

lemma rawSlice_span (E : Submodule ℂ Seq)
    (hE : ∀ x,finiteSeq x→x∈E) (hb : BaireMeasurableSet (rawSlice E))
    (hn : ¬ IsMeagre (rawSlice E)) :
    Submodule.span ℂ (Set.range rawBit) ≤ E := by
  have H := finiteFlip_residual hb hn (rawSlice_inv E hE)
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  obtain ⟨x,hx,y,hy,z,hz,h⟩ := binary_triple H v
  have hh : rawBit x + rawBit y - rawBit z = rawBit v := by
    simpa only [map_add,map_sub,rawBit_eq] using congrArg rawLin h
  rw [← hh]
  exact E.sub_mem (E.add_mem hx hy) hz

/-- Bennett–Kalton, Inclusion Theorems for K-Spaces (1973), p514,
corollary to Theorem 1: a FK-space containing the linear span of binary sequences
contains every bounded sequence. This is the only external theorem used in the repair. -/
def BKInclusion : Prop :=
  ∀ E : Submodule ℂ Seq, HasFK E →
    Submodule.span ℂ (Set.range rawBit) ≤ E → ∀ x, BddSeq x → x∈E

theorem repaired_conjecture (bk : BKInclusion) (E : Submodule ℂ Seq)
    (hf : HasFK E) (hE : ∀ x, finiteSeq x → x∈E)
    (hb : BaireMeasurableSet (rawSlice E)) (hn : ¬ IsMeagre (rawSlice E)) :
    ∀ x, BddSeq x → x∈E :=
  bk E hf (rawSlice_span E hE hb hn)

lemma slice_not_baire (i j : ℕ) (hij : i≠j) : ¬ BaireMeasurableSet (rawSlice (rawHyper i j)) := by
  intro hb
  have H := finiteFlip_residual hb (by rw [rawSlice_hyper]; exact slice_nonmeagre i j hij)
    (rawSlice_inv _ (fun _ h => rawHyper_finite _ _ h))
  rw [rawSlice_hyper] at H
  exact slice_compl_nonmeagre i j hij (by
    change ∀ᶠ x in residual Bits, x ∉ (slice i j)ᶜ
    exact Filter.mem_of_superset H (by simp))

end
end FKHyper

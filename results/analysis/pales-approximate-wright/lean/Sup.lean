import Model
namespace Pales
open Set
lemma rotationSup {H : ℝ → ℝ} (hb : BoundedOn (Icc 0 1) H)
    (u D : ℝ) (hs : ∀ v ∈ Icc (0:ℝ) 1, ∃ w ∈ Icc (0:ℝ) 1, H u + H v ≤ H w + D) :
    H u ≤ D := by
  obtain ⟨M,hM⟩ := hb
  let R := H '' Icc 0 1
  have ne : R.Nonempty := ⟨_,0,⟨le_rfl,zero_le_one⟩,rfl⟩
  have bd : BddAbove R := by
    refine ⟨M,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (le_abs_self _).trans (hM x hx)
  have h : sSup R ≤ sSup R + D - H u := by
    apply csSup_le ne
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,he⟩ := hs v hv
    have hw' : H w ≤ sSup R := le_csSup bd ⟨w,hw,rfl⟩
    linarith
  linarith
end Pales

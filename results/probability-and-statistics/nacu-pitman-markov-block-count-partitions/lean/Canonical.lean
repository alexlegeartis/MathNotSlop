import History
namespace EPPF
def repeatLabel {n k : ℕ} (f : Fin n → Fin k) (j : Fin k) : Fin (n+1) → Fin k :=
  Fin.snoc f j
lemma repeat_canonical {n k : ℕ} {f : Fin n → Fin k} (hf : canonical f) (b : Fin k) :
    canonical (repeatLabel f b) := by
  constructor
  · intro i
    obtain ⟨u,h⟩ := hf.1 i
    exact ⟨u.castSucc,by simp [repeatLabel,h]⟩
  intro i j hij t
  induction t using Fin.lastCases with
  | last =>
    intro _
    obtain ⟨u,h⟩ := hf.1 i
    exact ⟨u.castSucc,Fin.castSucc_lt_last _,by simp [repeatLabel,h]⟩
  | cast u =>
    intro he
    obtain ⟨s,hs,h⟩ := hf.2 i j hij u (by simpa [repeatLabel] using he)
    exact ⟨s.castSucc,by simpa using hs,by simp [repeatLabel,h]⟩
theorem canonical_exists {α : Type*} {n : ℕ} (g : Fin n → α) :
    ∃ k, ∃ f : Fin n → Fin k, canonical f ∧ ∀ i j, f i = f j ↔ g i = g j := by
  classical
  induction n with
  | zero =>
    exact ⟨0,id,⟨Function.surjective_id,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨k,f,hf,he⟩ := ih (fun i => g i.castSucc)
    by_cases hit : ∃ u : Fin n, g u.castSucc = g (Fin.last n)
    · obtain ⟨u,hu⟩ := hit
      refine ⟨k,repeatLabel f (f u),repeat_canonical hf _,?_⟩
      intro i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [repeatLabel,he,hu]
    · have miss : ∀ u : Fin n, g u.castSucc ≠ g (Fin.last n) := fun u e => hit ⟨u,e⟩
      refine ⟨k+1,fresh f,(canonical_fresh f).mpr hf,?_⟩
      intro i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [he,miss,fun i => (miss i).symm,fun i : Fin k => (Fin.castSucc_lt_last i).ne,
          fun i : Fin k => (Fin.castSucc_lt_last i).ne.symm]
end EPPF

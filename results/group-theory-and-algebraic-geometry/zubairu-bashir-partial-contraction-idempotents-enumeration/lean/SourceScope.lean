import Base
namespace ZB

lemma compose_assoc {n : ℕ} (f g h : PMap n) : compose (compose f g) h=compose f (compose g h) := by
  funext i; cases hi : f i <;> simp [compose,hi]
lemma contract_comp {n : ℕ} {f g : PMap n} (hf : Contract f) (hg : Contract g) : Contract (compose f g) := by
  intro i j p q hi hj
  unfold compose at hi hj
  cases ha : f i with
  | none => simp [ha] at hi
  | some a =>
    cases hb : f j with
    | none => simp [hb] at hj
    | some b =>
      have hp : g a=some p := by simpa [ha] using hi
      have hq : g b=some q := by simpa [hb] using hj
      exact (hg a b p q hp hq).trans (hf i j a b ha hb)
lemma idem_image_iff {n : ℕ} (f : PMap n) : Idem f ↔ imageSet f=fixSet f := by
  refine ⟨image_fixed f,?_⟩
  intro h
  apply (idem_iff f).mpr
  intro i j hj
  have hm : j∈imageSet f := (mem_imageSet f j).mpr ⟨i,hj⟩
  rw [h,mem_fixSet] at hm
  exact hm
end ZB

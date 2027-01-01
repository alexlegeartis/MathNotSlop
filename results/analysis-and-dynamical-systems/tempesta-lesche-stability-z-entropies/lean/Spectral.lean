import Base
namespace ZE
variable {S : ℕ → Type} (eig : ∀ {W}, S W → Prob W)
    (dist : ∀ {W}, S W → S W → ℝ)
def Qvalues (G : GroupLog) (α t : ℝ) : Set ℝ :=
  {r | ∃ W : ℕ, 2 ≤ W ∧ ∃ x y : S W, dist x y ≤ t ∧ chg G α (eig x) (eig y) = r}

lemma spectral_values (G : GroupLog) (α t : ℝ)
    (contract : ∀ {W} (x y : S W), tv (eig x) (eig y) ≤ dist x y)
    (diag : ∀ {W} (p q : Prob W), ∃ x y : S W, dist x y ≤ tv p q ∧
      (∀ a, power a (eig x) = power a p) ∧ (∀ a, power a (eig y) = power a q)) :
    Qvalues @eig @dist G α t = values G α t := by
  ext r
  constructor
  · rintro ⟨W,h,x,y,e,g⟩
    exact ⟨W,h,eig x,eig y,(contract x y).trans e,g⟩
  · rintro ⟨W,h,p,q,e,g⟩
    obtain ⟨x,y,d,u,v⟩ := diag p q
    refine ⟨W,h,x,y,d.trans e,?_⟩
    unfold chg at g ⊢
    rw [u α,v α]
    exact g
end ZE

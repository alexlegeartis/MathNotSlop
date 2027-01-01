import Spectral
namespace ZE
variable {S : ℕ → Type} (eig : ∀ {W}, S W → Prob W)
    (dist : ∀ {W}, S W → S W → ℝ)
lemma spectral_stable (G : GroupLog) (α : ℝ)
    (eq : ∀ t, Qvalues @eig @dist G α t = values G α t) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ W : ℕ, 2 ≤ W → ∀ x y : S W,
      dist x y ≤ δ → chg G α (eig x) (eig y) < ε) ↔ Stable G α := by
  constructor <;> intro H ε he <;> obtain ⟨δ,hd,b⟩ := H ε he <;>
    refine ⟨δ,hd,?_⟩
  · intro W hw p q h
    have e : chg G α p q ∈ Qvalues @eig @dist G α δ := by
      rw [eq]; exact ⟨W,hw,p,q,h,rfl⟩
    obtain ⟨k,hk,x,y,hxy,r⟩ := e
    exact r ▸ b k hk x y hxy
  · intro W hw x y h
    have e : chg G α (eig x) (eig y) ∈ values G α δ := by
      rw [← eq]; exact ⟨W,hw,x,y,h,rfl⟩
    obtain ⟨k,hk,p,q,hpq,r⟩ := e
    exact r ▸ b k hk p q hpq
end ZE

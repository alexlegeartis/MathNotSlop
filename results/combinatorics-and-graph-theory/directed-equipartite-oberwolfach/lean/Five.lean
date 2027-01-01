import Core
open Function
namespace Oberwolfach

theorem least_five {V : Type*} {f : V → V} {x : V}
    (hp : f^[5] x = x) (hn : f x ≠ x) :
    ∀ k : ℕ, 0 < k → k < 5 → f^[k] x ≠ x := by
  intro k hk hk' h
  apply hn
  have hc : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact h
  · change f (f x) = x at h
    change f (f (f (f (f x)))) = x at hp
    rw [h,h] at hp
    exact hp
  · have hh : f (f (f (f (f (f x))))) = x := by
      change f (f (f x)) = x at h
      rw [h,h]
    change f (f (f (f (f x)))) = x at hp
    rw [hp] at hh
    exact hh
  · change f (f (f (f x))) = x at h
    change f (f (f (f (f x)))) = x at hp
    rw [h] at hp
    exact hp
end Oberwolfach

import Select
import Mathlib.Data.Fintype.Prod
open Set
namespace Fair
variable {T A I J C : Type*} [Finite I] [Finite J]
theorem global_separation (edge : I → J → T → A) (mark : I → J) (ok : (J ≃ J) → Prop)
    (allowed : Set T) (inf : allowed.Infinite)
    (inj : ∀ i, InjOn (edge i (mark i)) allowed)
    (localSep : ∀ x ∈ allowed, ∀ i k, i ≠ k → ∀ σ : J ≃ J, ok σ → ∃ j, edge i j x ≠ edge k (σ j) x)
    (num : C → ℕ) (hin : Function.Injective num) :
    ∃ t : C → T, (∀ c, t c ∈ allowed) ∧
      ∀ c d : C, ∀ i k : I, (c,i) ≠ (d,k) → ∀ σ : J ≃ J, ok σ →
        ∃ j, edge i j (t c) ≠ edge k (σ j) (t d) := by
  classical
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite J
  obtain ⟨u,hu,avoid⟩ := Fair.select (fun i => edge i (mark i))
    (fun p : I × J => edge p.1 p.2) allowed inf inj
  refine ⟨fun c => u (num c),fun c => hu _,?_⟩
  intro c d i k h σ hs
  rcases lt_trichotomy (num c) (num d) with e|e|e
  · refine ⟨σ.symm (mark k),?_⟩
    rw [σ.apply_symm_apply]
    exact (avoid _ _ e k (i,σ.symm (mark k))).symm
  · have eq := hin e
    subst d
    exact localSep _ (hu _) i k (fun f => h (by rw [f])) σ hs
  · exact ⟨mark i,avoid _ _ e i (k,σ (mark i))⟩
end Fair
